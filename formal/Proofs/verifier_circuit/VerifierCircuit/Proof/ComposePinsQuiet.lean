module

public import VerifierCircuit.Proof.MerkleAbsorb

public import VerifierCircuit.Proof.ComposePinsCore
public import Spec.VerifierCircuit.Walk
public import Spec.VerifierCircuit.Whir
import Batteries.Control.Lemmas
import Std.Data.TreeMap.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- A recorder action that performs no join. -/
def Quietly {α : Type} (f : Build α) : Prop :=
  ∀ {s x t}, f.run s = some (x,t) → s.parent.size = s.values.size → Quiet s t

/-- A walk action that performs no join, from any transcript. -/
def WalkQuietly {α : Type} (f : Walk α) : Prop := ∀ tr, Quietly (f.run tr)

variable {α β : Type}

theorem Quietly.pure (x : α) : Quietly (pure x : Build α) := by
  rintro s _ _ ⟨⟩ _; exact Quiet.refl s

theorem Quietly.bind {f : Build α} {g : α → Build β} (first : Quietly f) (next : ∀ x, Quietly (g x)) :
    Quietly (f >>= g) := by
  intro s y u run size
  obtain ⟨⟨x,t⟩,hf,hg⟩ := Option.bind_eq_some_iff.mp run
  have q := first hf size
  exact q.trans (next x hg (q.values size))

theorem Quietly.map {f : Build α} (g : α → β) (h : Quietly f) : Quietly (g <$> f) := by
  rw [← bind_pure_comp]; exact Quietly.bind h fun _ => Quietly.pure _

theorem Quietly.get : Quietly (get : Build Builder) := by
  rintro s _ _ ⟨⟩ _; exact Quiet.refl s

theorem Quietly.option (x : Option α) : Quietly (liftM x : Build α) := by
  intro s y t run _; cases x <;> cases run; exact Quiet.refl s

theorem Quietly.fail : Quietly (failure : Build α) := by
  intro s x t run; simp at run

theorem Quietly.guard (p : Prop) [Decidable p] : Quietly (guard (f := Build) p) := by
  unfold _root_.guard; split; exacts [Quietly.pure (), Quietly.fail]

/-- An update of the circuit alone. -/
theorem Quietly.circuit (f : Builder → Circuit) : Quietly (modify fun s : Builder => {s with circuit := f s}) := by
  rintro s _ _ ⟨⟩ _
  exact ⟨Nat.le_refl _,fun _ _ => rfl,fun _ a b => absurd b (Nat.not_lt_of_le a),fun _ _ h => .inl h,fun _ _ h => h,id⟩

theorem Quietly.list (xs : List α) {f : α → Build β} (h : ∀ x, Quietly (f x)) : Quietly (xs.mapM f) := by
  induction xs with
  | nil => exact Quietly.pure _
  | cons x xs ih => rw [List.mapM_cons]; exact Quietly.bind (h x) fun _ => Quietly.bind ih fun _ => Quietly.pure _

theorem Quietly.vector {n : Nat} (xs : Vector α n) {f : α → Build β} (h : ∀ x, Quietly (f x)) :
    Quietly (xs.mapM f) := by
  intro s a t run size
  have eq : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  exact Quietly.list xs.toList h (x := a.toList) (by rw [← eq]; simp only [StateT.run_map,run]; rfl) size

theorem Quietly.fold (xs : List α) (a : β) {f : β → α → Build β} (h : ∀ v x, Quietly (f v x)) :
    Quietly (xs.foldlM f a) := by
  induction xs generalizing a with
  | nil => exact Quietly.pure _
  | cons x xs ih => rw [List.foldlM_cons]; exact Quietly.bind (h a x) ih

theorem Quietly.loop (xs : List α) (a : β) {f : α → β → Build (ForInStep β)} (h : ∀ x v, Quietly (f x v)) :
    Quietly (forIn xs a f) := by
  induction xs generalizing a with
  | nil => exact Quietly.pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact Quietly.bind (h _ _) fun step => by cases step <;> first | exact Quietly.pure _ | exact ih _

theorem Quietly.range (r : Std.Legacy.Range) (a : β) {f : Nat → β → Build (ForInStep β)}
    (h : ∀ x v, Quietly (f x v)) : Quietly (forIn r a f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact Quietly.loop _ _ h

section
variable {f : Build α} {s t : Builder} {x : α} {w : Word}

end

theorem WalkQuietly.pure (x : α) : WalkQuietly (pure x : Walk α) := fun tr => Quietly.pure (x,tr)

theorem WalkQuietly.bind {f : Walk α} {g : α → Walk β} (first : WalkQuietly f) (next : ∀ x, WalkQuietly (g x)) :
    WalkQuietly (f >>= g) := by
  intro tr; rw [StateT.run_bind]; exact Quietly.bind (first tr) fun ⟨x,u⟩ => next x u

theorem WalkQuietly.lift {f : Build α} (h : Quietly f) : WalkQuietly (liftM f : Walk α) :=
  fun tr => Quietly.bind h fun x => Quietly.pure (x,tr)

theorem WalkQuietly.get : WalkQuietly (get : Walk Transcript) := fun tr => Quietly.pure (tr,tr)

theorem WalkQuietly.set (tr : Transcript) : WalkQuietly (set tr : Walk Unit) := fun _ => Quietly.pure ((),tr)

theorem WalkQuietly.modify (f : Transcript → Transcript) : WalkQuietly (modify f : Walk Unit) :=
  fun tr => Quietly.pure ((),f tr)

theorem WalkQuietly.fail : WalkQuietly (failure : Walk α) := by
  intro tr s x t run; simp at run

theorem WalkQuietly.guard (p : Prop) [Decidable p] : WalkQuietly (guard (f := Walk) p) := by
  unfold _root_.guard; split; exacts [WalkQuietly.pure (), WalkQuietly.fail]

theorem WalkQuietly.list (xs : List α) {f : α → Walk β} (h : ∀ x, WalkQuietly (f x)) : WalkQuietly (xs.mapM f) := by
  induction xs with
  | nil => exact WalkQuietly.pure _
  | cons x xs ih =>
    rw [List.mapM_cons]; exact WalkQuietly.bind (h x) fun _ => WalkQuietly.bind ih fun _ => WalkQuietly.pure _

theorem WalkQuietly.loop (xs : List α) (a : β) {f : α → β → Walk (ForInStep β)} (h : ∀ x v, WalkQuietly (f x v)) :
    WalkQuietly (forIn xs a f) := by
  induction xs generalizing a with
  | nil => exact WalkQuietly.pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact WalkQuietly.bind (h _ _) fun step => by cases step <;> first | exact WalkQuietly.pure _ | exact ih _

theorem WalkQuietly.range (r : Std.Legacy.Range) (a : β) {f : Nat → β → Walk (ForInStep β)}
    (h : ∀ x v, WalkQuietly (f x v)) : WalkQuietly (forIn r a f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact WalkQuietly.loop _ _ h

section
variable {f : Walk α} {tr u : Transcript} {s t : Builder} {x : α} {w : Word}

end

/-- One step of a proof that an action is quiet. Each group of new lemmas below extends it. -/
syntax "quiet_step" : tactic

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | assumption
  | apply Quietly.get | apply Quietly.option | apply Quietly.fail | apply Quietly.guard | apply Quietly.circuit
  | apply WalkQuietly.get | apply WalkQuietly.set | apply WalkQuietly.modify | apply WalkQuietly.fail
  | apply WalkQuietly.guard | apply WalkQuietly.lift
  | apply Quietly.pure | apply Quietly.map | apply Quietly.loop | apply Quietly.range | apply Quietly.fold
  | apply Quietly.vector | apply Quietly.list | apply Quietly.bind
  | apply WalkQuietly.pure | apply WalkQuietly.map | apply WalkQuietly.loop | apply WalkQuietly.range
  | apply WalkQuietly.fold | apply WalkQuietly.list | apply WalkQuietly.bind
  | dsimp only | split | intro x)

/-- Allocating one word keeps every class and caches at most that word. -/
private theorem quiet_push (s : Builder) (v : UInt64) (c : Std.TreeMap UInt64 Word)
    (size : s.parent.size = s.values.size)
    (pins : ∀ (k : UInt64) (j : Word), c[k]? = some j → s.constants[k]? = some j ∨ j = s.parent.size)
    (keep : ∀ (k : UInt64) (j : Word), s.constants[k]? = some j → c[k]? = some j) :
    Quiet s {s with values := s.values.push v, parent := s.parent.push s.values.size, constants := c} := by
  refine ⟨by simp, fun i h => ?_, fun i lo hi => ?_, fun k j h => ?_, keep, fun _ => by simp [size]⟩
  · simp [getElem!_def, Array.getElem?_push, Nat.ne_of_lt h]
  · simp only [Array.size_push] at hi
    obtain rfl : i = s.parent.size := by word_omega
    rw [← size]; simp
  · rcases pins k j h with old | rfl
    · exact .inl old
    · exact .inr ⟨Nat.le_refl _, by simp⟩

theorem Word.free_quiet (v : UInt64) : Quietly (Word.free v) := by
  rintro s _ _ ⟨⟩ size; exact quiet_push s v s.constants size (fun _ _ h => .inl h) fun _ _ h => h

/-- A cache hit changes nothing. A miss allocates a new word and caches only that word. -/
theorem Word.constant_quiet (v : UInt64) : Quietly (Word.constant v) := by
  intro s x t run size
  cases h : s.constants[v]? <;> simp [Word.constant,h,Word.free] at run <;> obtain ⟨rfl,rfl⟩ := run
  · refine quiet_push s v _ size (fun k j hk => ?_) fun k j hk => ?_
    · rw [Std.TreeMap.getElem?_insert] at hk
      split at hk
      · cases hk; exact .inr size.symm
      · exact .inl hk
    · rw [Std.TreeMap.getElem?_insert]
      split
      · rename_i e; obtain rfl := Std.LawfulEqCmp.eq_of_compare e; simp [h] at hk
      · exact hk
  · exact Quiet.refl s

theorem Word.value_quiet (i : Word) : Quietly (Word.value i) := by unfold Word.value; repeat quiet_step
theorem Word.expose_quiet (i : Word) : Quietly (Word.expose i) := by unfold Word.expose; repeat quiet_step
theorem Val.value_quiet (v : Val) : Quietly v.value := by unfold Val.value; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply Word.free_quiet | apply Word.constant_quiet | apply Word.value_quiet | apply Word.expose_quiet
  | apply Val.value_quiet)

theorem gate_quiet (a b c : Ext) : Quietly (gate a b c) := by unfold gate; repeat quiet_step
theorem Val.free_quiet (v : E) : Quietly (Val.free v) := by unfold Val.free; repeat quiet_step
theorem keccak_f_quiet (input : Lanes) : Quietly (keccak_f input) := by unfold keccak_f; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply gate_quiet | apply Val.free_quiet | apply keccak_f_quiet)

theorem Val.limbs_quiet (v : Val) : Quietly v.limbs := by unfold Val.limbs; repeat quiet_step
theorem Val.add_quiet (a b : Val) : Quietly (a.add b) := by unfold Val.add; repeat quiet_step
theorem freeRecord_quiet (p : E × E) : Quietly (freeRecord p) := by unfold freeRecord; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply Val.limbs_quiet | apply Val.add_quiet | apply freeRecord_quiet)

theorem Val.scale_quiet (x : Ext) (k l : E) : Quietly (Val.scale x k l) := by unfold Val.scale; repeat quiet_step
theorem recordShuffle_quiet (src dst : List (Val × Val)) : Quietly (recordShuffle src dst) := by
  unfold recordShuffle; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply Val.scale_quiet | apply recordShuffle_quiet)

theorem Val.mul_quiet (a b : Val) : Quietly (a.mul b) := by unfold Val.mul; repeat quiet_step
theorem assignShuffle_quiet (rows : List (Val × Val)) (values : List (E × E)) :
    Quietly (assignShuffle rows values) := by unfold assignShuffle; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply Val.mul_quiet | apply assignShuffle_quiet)

theorem shuffle_quiet (rows : List (Val × Val)) (dest : List Nat) : Quietly (shuffle rows dest) := by
  unfold shuffle; repeat quiet_step
theorem pack_quiet (bits : List Val) (start : Nat) : Quietly (pack bits start) := by unfold pack; repeat quiet_step

theorem sum_quiet (xs : List Val) : Quietly (sum xs) := by unfold sum; repeat quiet_step
theorem product_quiet (xs : List Val) : Quietly (product xs) := by unfold product; repeat quiet_step
theorem eqKernel_quiet (point : List Val) : Quietly (eqKernel point) := by unfold eqKernel; repeat quiet_step

theorem foldPairs_quiet (f : Val → Val → Build Val) (h : ∀ a b, Quietly (f a b)) : ∀ xs, Quietly (foldPairs f xs)
  | [] => Quietly.pure _
  | [_] => Quietly.fail
  | a :: b :: rest => Quietly.bind (h a b) fun _ => Quietly.bind (foldPairs_quiet f h rest) fun _ => Quietly.pure _

theorem eqEval_quiet (left right : List Val) : Quietly (eqEval left right) := by unfold eqEval; repeat quiet_step
theorem dot_quiet (left right : List Val) : Quietly (dot left right) := by unfold dot; repeat quiet_step
theorem powers_quiet (base : Val) (count : Nat) : Quietly (powers base count) := by unfold powers; repeat quiet_step
theorem paddingWeight_quiet (point bs : List Val) : Quietly (paddingWeight point bs) := by
  unfold paddingWeight; repeat quiet_step
theorem indexMle_quiet (point : List Val) : Quietly (indexMle point) := by unfold indexMle; repeat quiet_step
theorem polyEval_quiet (cs : List Val) (r : Val) : Quietly (polyEval cs r) := by unfold polyEval; repeat quiet_step

theorem SymForm.addTerms_quiet (f : SymForm) (terms : List (List Nat × Val)) (w : Val) :
    Quietly (f.addTerms terms w) := by unfold SymForm.addTerms; repeat quiet_step
theorem SymForm.evaluate_quiet (f : SymForm) (vs : List Val) : Quietly (f.evaluate vs) := by
  unfold SymForm.evaluate; repeat quiet_step

theorem frobenius8_quiet (v : Val) (p : Nat) : Quietly (frobenius8 v p) := by unfold frobenius8; repeat quiet_step
theorem ringPsi_quiet (v : Val) (g : List Val) : Quietly (ringPsi v g) := by unfold ringPsi; repeat quiet_step
theorem ringWeight_quiet (r point cs : List Val) : Quietly (ringWeight r point cs) := by
  unfold ringWeight; repeat quiet_step

theorem KeccakGkr.correlation_quiet (factors : List (Array Val)) (shift : Nat) :
    Quietly (KeccakGkr.correlation factors shift) := by unfold KeccakGkr.correlation; repeat quiet_step
theorem KeccakGkr.layerPoint_quiet (t : Val) : Quietly (KeccakGkr.layerPoint t) := by
  unfold KeccakGkr.layerPoint; repeat quiet_step
theorem KeccakGkr.weightsOf_quiet (windows : Nat → List LeanVM.Protocol.Verifier.Window) (ws : List Val) (len : Nat) :
    Quietly (KeccakGkr.weightsOf windows ws len) := by unfold KeccakGkr.weightsOf; repeat quiet_step

theorem Sponge.new_quiet (iv : Digest256) (input : Digest) : Quietly (Sponge.new iv input) := by
  unfold Sponge.new; repeat quiet_step
theorem Sponge.duplex_quiet (s : Sponge) : Quietly s.duplex := by unfold Sponge.duplex; repeat quiet_step
theorem Sponge.challenge_quiet (s : Sponge) : Quietly s.challenge := by unfold Sponge.challenge; repeat quiet_step
theorem Transcript.read_quiet (side : Side) (size : Nat) : WalkQuietly (Transcript.read side size) := by
  unfold Transcript.read; repeat quiet_step

theorem Merkle.hash_quiet (ws : List Word) : Quietly (Merkle.hash ws) := by
  rw [HashBlocks.by_round]
  unfold HashBlocks.pads HashBlocks.padWord HashBlocks.hashRound HashBlocks.hashResult
    Merkle.absorbBlock Merkle.mix
  repeat quiet_step

theorem Whir.coordinates_quiet (mu : Nat) (qs : List Val) : Quietly (Whir.coordinates mu qs) := by
  unfold Whir.coordinates; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply shuffle_quiet | apply pack_quiet | apply sum_quiet | apply product_quiet | apply eqKernel_quiet
  | apply foldPairs_quiet | apply eqEval_quiet | apply dot_quiet | apply powers_quiet | apply paddingWeight_quiet
  | apply indexMle_quiet | apply polyEval_quiet | apply SymForm.addTerms_quiet | apply SymForm.evaluate_quiet
  | apply frobenius8_quiet | apply ringPsi_quiet | apply ringWeight_quiet
  | apply KeccakGkr.correlation_quiet | apply KeccakGkr.layerPoint_quiet | apply KeccakGkr.weightsOf_quiet
  | apply Sponge.new_quiet | apply Sponge.duplex_quiet | apply Sponge.challenge_quiet | apply Transcript.read_quiet
  | apply Merkle.hash_quiet | apply Merkle.digest_quiet | apply Merkle.switch_quiet | apply Whir.coordinates_quiet)

theorem multilinearEval_quiet (values point : List Val) : Quietly (multilinearEval values point) := by
  unfold multilinearEval; repeat quiet_step
theorem ringCoefficients_quiet (f g : List Val) : Quietly (ringCoefficients f g) := by
  unfold ringCoefficients; repeat quiet_step
theorem ringTarget_quiet (s f g : List Val) : Quietly (ringTarget s f g) := by unfold ringTarget; repeat quiet_step

theorem KeccakGkr.shifts_quiet (lanes scale : List Val) : Quietly (KeccakGkr.shifts lanes scale) := by
  unfold KeccakGkr.shifts; repeat quiet_step
theorem KeccakGkr.instanceWeights_quiet (s : Val) : Quietly (KeccakGkr.instanceWeights s) := by
  unfold KeccakGkr.instanceWeights; repeat quiet_step
theorem KeccakGkr.outputWeights_quiet (ws : List Val) : Quietly (KeccakGkr.outputWeights ws) := by
  unfold KeccakGkr.outputWeights; repeat quiet_step

theorem Sponge.absorb_quiet (s : Sponge) (v : Val) (tag : UInt64) : Quietly (s.absorb v tag) := by
  unfold Sponge.absorb; repeat quiet_step
theorem Sponge.sample_quiet (s : Sponge) : Quietly s.sample := by unfold Sponge.sample; repeat quiet_step
theorem Transcript.new_quiet (proof : LeanVM.Protocol.Compile.Bytes) (iv : Digest256) (input : Digest) :
    Quietly (Transcript.new proof iv input) := by unfold Transcript.new; repeat quiet_step
theorem Transcript.word_quiet : WalkQuietly Transcript.word := by unfold Transcript.word; repeat quiet_step

theorem Merkle.readPaths_quiet (sorted : List Nat) (height width : Nat) :
    WalkQuietly (Merkle.readPaths sorted height width) := by unfold Merkle.readPaths; repeat quiet_step

theorem Whir.novelEval_quiet (coefficients what : List Val) : Quietly (Whir.novelEval coefficients what) := by
  unfold Whir.novelEval; repeat quiet_step
theorem Whir.Glued.atPoint_quiet (g : Whir.Glued) (point : List Val) : Quietly (g.atPoint point) := by
  unfold Whir.Glued.atPoint; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply multilinearEval_quiet | apply eqAbove_quiet | apply ringCoefficients_quiet | apply ringTarget_quiet
  | apply KeccakGkr.shifts_quiet | apply KeccakGkr.instanceWeights_quiet | apply KeccakGkr.outputWeights_quiet
  | apply Sponge.absorb_quiet | apply Sponge.sample_quiet | apply Transcript.new_quiet | apply Transcript.word_quiet
  | apply Merkle.pair_quiet | apply Merkle.capNode_quiet | apply Merkle.readPaths_quiet
  | apply Whir.novelEval_quiet | apply Whir.Glued.atPoint_quiet)

theorem KeccakGkr.Weights.row_quiet (w : KeccakGkr.Weights) (scale : List Val) : Quietly (w.row scale) := by
  unfold KeccakGkr.Weights.row; repeat quiet_step
theorem Sponge.absorbNonce_quiet (s : Sponge) (v : Val) : Quietly (s.absorbNonce v) := by
  unfold Sponge.absorbNonce; repeat quiet_step
theorem Transcript.next_quiet : WalkQuietly Transcript.next := by unfold Transcript.next; repeat quiet_step
theorem Transcript.observe_quiet (v : Val) : WalkQuietly (Transcript.observe v) := by
  unfold Transcript.observe; repeat quiet_step
theorem Transcript.sample_quiet : WalkQuietly Transcript.sample := by unfold Transcript.sample; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply KeccakGkr.Weights.row_quiet | apply Sponge.absorbNonce_quiet | apply Transcript.next_quiet
  | apply Transcript.observe_quiet | apply Transcript.sample_quiet)

theorem KeccakGkr.Weights.atPoint_quiet (w : KeccakGkr.Weights) (localPt laneEq zEq : List Val) :
    Quietly (w.atPoint localPt laneEq zEq) := by unfold KeccakGkr.Weights.atPoint; repeat quiet_step
theorem KeccakGkr.slotRow_quiet (h : Nat) (c : KeccakGkr.Claim) (first count : Nat) (slots : List Val) :
    Quietly (KeccakGkr.slotRow h c first count slots) := by unfold KeccakGkr.slotRow; repeat quiet_step
theorem Transcript.nextScalar_quiet : WalkQuietly Transcript.nextScalar := by
  unfold Transcript.nextScalar; repeat quiet_step
theorem Transcript.nextDigest_quiet : WalkQuietly Transcript.nextDigest := by
  unfold Transcript.nextDigest; repeat quiet_step
theorem Transcript.samples_quiet (n : Nat) : WalkQuietly (Transcript.samples n) := by
  unfold Transcript.samples; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply KeccakGkr.Weights.atPoint_quiet | apply KeccakGkr.slotRow_quiet | apply Transcript.nextScalar_quiet
  | apply Transcript.nextDigest_quiet | apply Transcript.samples_quiet)

theorem Transcript.nextScalars_quiet (n : Nat) : WalkQuietly (Transcript.nextScalars n) := by
  unfold Transcript.nextScalars; repeat quiet_step
theorem keccakClaims_quiet (out input : List Val) : WalkQuietly (keccakClaims out input) := by
  unfold keccakClaims; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply Transcript.nextScalars_quiet | apply ringSwitch_quiet | apply readOod_quiet | apply keccakClaims_quiet)

theorem Transcript.sumcheckRoundPoly_quiet (count : Nat) (claim : Val) (eqFactor : Option Val) :
    WalkQuietly (Transcript.sumcheckRoundPoly count claim eqFactor) := by
  unfold Transcript.sumcheckRoundPoly; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible apply Transcript.sumcheckRoundPoly_quiet)

theorem sumcheck_quiet (claim : Val) (count : Nat) (equalities : List (Option Val)) :
    WalkQuietly (sumcheck claim count equalities) := by unfold sumcheck; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible apply sumcheck_quiet)

end VerifierCircuit.Proof.Pins
