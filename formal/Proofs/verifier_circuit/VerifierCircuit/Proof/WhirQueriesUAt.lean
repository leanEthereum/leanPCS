module

public import VerifierCircuit.Proof.WhirQueriesUWindows
import LeanPcs.Field
import Batteries.Control.Lemmas

/-! # The query indices of a WHIR level at a satisfying assignment

At a level that the class has, the query slots read as the stock indices of `sampleQueriesAfter` at the class's tree
height, with the slots past the class's count copies of slot 0, and each index is below `2^height` (`queriesU_at`).
The proof runs over the samples after the first (`loop_at`): the samples of the class read as the stock challenges,
the later ones as zero, and the windows of the class's height as `stockIndices` of the samples so far
(`stockIndices_snoc`). At a level that the class does not have, each sample mask reads zero and the queries read no
proof word (`queriesU_at_off`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (eToNat)

theorem eToNat_eOfNat {x : Nat} (hx : x < 2 ^ 64) : eToNat (eOfNat x) = x := by
  simp [eToNat, eOfNat, ofK, E.limb, LeanVM.Protocol.Verifier.kToNat, K.ofBits]
  omega

theorem stockIndices_lt {depth count : Nat} {samples : List Nat} : ∀ x ∈ stockIndices depth count samples,
    x < 2 ^ depth := by
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem stockIndices_length (depth count : Nat) (samples : List Nat) :
    (stockIndices depth count samples).length = count := by
  simp [stockIndices]

/-- Samples past the last one that the indices read change nothing. -/
theorem stockIndices_append {depth count : Nat} {samples : List Nat} (h : count ≤ samples.length * (192 / depth))
    (more : List Nat) : stockIndices depth count (samples ++ more) = stockIndices depth count samples := by
  unfold stockIndices
  refine List.map_congr_left fun j hj => ?_
  have lt : j / (192 / depth) < samples.length := by
    have hj := List.mem_range.mp hj
    have pos : 0 < 192 / depth := by
      rcases Nat.eq_zero_or_pos (192 / depth) with e | e
      · rw [e, Nat.mul_zero] at h; omega
      · exact e
    exact (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left lt]

/-- One more sample adds its windows of the slots of sample `i`. -/
theorem stockIndices_snoc {depth i count N : Nat} {samples : List Nat} (hi : samples.length = i) :
    stockIndices depth (min ((i + 1) * (192 / depth)) count) (samples ++ [N]) =
      stockIndices depth (min (i * (192 / depth)) count) samples ++
        (List.range (min ((i + 1) * (192 / depth)) count - min (i * (192 / depth)) count)).map
          fun c => (N >>> (c * depth)) % 2 ^ depth := by
  unfold stockIndices
  generalize 192 / depth = W
  have split : min ((i + 1) * W) count =
      min (i * W) count + (min ((i + 1) * W) count - min (i * W) count) := by
    rw [Nat.succ_mul]
    omega
  conv_lhs => rw [split, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.mp hj
    have lt : j / W < samples.length := by
      rw [hi]
      rcases Nat.eq_zero_or_pos W with e | e
      · subst e; simp at hj
      · exact (Nat.div_lt_iff_lt_mul e).mpr (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left lt]
  · refine List.map_congr_left fun c hc => ?_
    have hc := List.mem_range.mp hc
    have full : min (i * W) count = i * W := by
      rw [Nat.succ_mul] at hc
      omega
    have cw : c < W := by
      rw [Nat.succ_mul] at hc
      omega
    simp only [Function.comp_apply, full, Nat.add_comm (i * W) c, Nat.add_mul_div_right _ _ (by omega : 0 < W),
      Nat.div_eq_of_lt cw, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt cw,
      List.getD_eq_getElem?_getD]
    subst hi
    simp

/-- The slots read as the windows of the class's height, slot 0 where the query mask reads zero. -/
theorem slotsOf_checked {s : Builder} (hs : Allocated s) {level : Universal.Whir.Level}
    (hheight : OneHotBound level.height s) (hq : ListBound level.queries s) {windows : List (List Val)}
    (hw : ∀ ws ∈ windows, ListBound ws s) :
    Checked s (slotsOf level windows)
      (fun positions b => ListBound positions b ∧ positions.length = max 1 level.queries.length)
      (fun w positions => ∀ height count, OneHotReads w level.height height →
        height - level.height.low < windows.length →
        level.queries.map (eval w) = (List.range level.queries.length).map (fun j => if j < count then 1 else 0) →
        positions.map (eval w) = (List.range (max 1 level.queries.length)).map fun j =>
          eval w ((windows.getD (height - level.height.low) []).getD (if j < count then j else 0) (.constant 0))) := by
  let slot := fun (w : Word → UInt64) (height j : Nat) =>
    eval w ((windows.getD (height - level.height.low) []).getD j (.constant 0))
  have slot_checked (j : Nat) {t : Builder} (ht : Allocated t) (st : s.values.size ≤ t.values.size) :
      Checked t (level.height.select (windows.map fun ws => ws.getD j (.constant 0))) ValBound
        (fun w x => ∀ height, OneHotReads w level.height height → height - level.height.low < windows.length →
          eval w x = slot w height j) := by
    refine (oneHot_select_reads ht (hheight.grow st) fun v hv => ?_).imp (fun _ _ _ _ h => h)
      fun w x _ h height reads lt => ?_
    · obtain ⟨ws, hws, rfl⟩ := List.mem_map.mp hv
      rw [List.getD_eq_getElem?_getD]
      cases e : ws[j]? with
      | none => exact constant_bound 0 t
      | some v => exact listBound_grow (hw ws hws) st v (List.mem_of_getElem? e)
    · rw [h height reads, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt]
      simp only [Option.map_some, Option.getD_some, slot, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
  unfold slotsOf
  refine Checked.seq (slot_checked 0 hs le_rfl) fun first t ht st hfirst => ?_
  refine Checked.seq (Checked.mapM _ ValBound (fun w (x : Val × Nat) v => ∀ height count,
      OneHotReads w level.height height → height - level.height.low < windows.length →
      eval w x.1 = (if x.2 < count then 1 else 0) → eval w first = slot w height 0 →
      eval w v = slot w height (if x.2 < count then x.2 else 0))
    (fun _ _ _ h st => valBound_grow h st) _ ht fun x hx u hu tu => ?_) fun rest u hu tu ⟨rlen, hrest⟩ => ?_
  · obtain ⟨active, j⟩ := x
    have hactive : ValBound active u := by
      obtain ⟨_, e⟩ := List.mem_zipIdx' (List.mem_of_mem_drop hx)
      exact valBound_grow (hq active (e ▸ List.getElem_mem _)) (st.trans tu)
    refine Checked.seq (slot_checked j hu (st.trans tu)) fun sl v hv uv hsl => ?_
    refine (mux_checked hv (valBound_grow hactive uv) hsl (valBound_grow hfirst (tu.trans uv))).imp
      (fun _ _ _ _ h => h) fun w m _ muxRead slRead height count reads lt act firstRead => ?_
    rw [muxRead, act, firstRead, slRead height reads lt]
    split
    · rw [one_mul, add_assoc, LeanPcs.Field.add_self_E, add_zero]
    · rw [zero_mul, zero_add]
  · refine Checked.pure hu ⟨fun v hv => ?_, by simp [rlen]; omega⟩
      fun w _ restRead firstRead height count reads lt masks => ?_
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact valBound_grow hfirst tu
      · exact hrest v hv
    · have len : max 1 level.queries.length = rest.length + 1 := by simp [rlen]; omega
      rw [len, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, firstRead height reads lt]
      congr 1
      · simp [slot]
      · refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
        have hj : j < (level.queries.zipIdx.drop 1).length := by simp at h₁ ⊢; omega
        have e := (List.forall₂_iff_get.mp restRead).2 j hj (by simpa using h₁)
        simp only [List.get_eq_getElem, List.getElem_drop, List.getElem_zipIdx, Nat.zero_add] at e
        have mask : eval w level.queries[1 + j] = if 1 + j < count then 1 else 0 := by
          have m := List.getElem_of_eq masks (i := 1 + j) (by simp at hj ⊢; omega)
          simpa using m
        rw [List.getElem_map, e height count reads lt mask (firstRead height reads lt)]
        simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Nat.succ_eq_add_one,
          Nat.add_comm j 1, slot]

/-- A program that equals another where the precondition holds. -/
theorem CheckedAtU.program {α β : Type} {w : Word → UInt64} {s : Builder} {t : Transcript} {f : Walk α}
    {p p' : VerifierProgram β} {v : α → β} {B : α → Builder → Prop} {pre : Prop} {post : α → Prop}
    (h : CheckedAtU w s t f p v B pre post) (e : pre → p = p') : CheckedAtU w s t f p' v B pre post :=
  ⟨fun run => let ⟨hb, sb, hu, ha, law⟩ := h.check run
    ⟨hb, sb, hu, ha, fun sat => (law sat).imp_right fun go ok => e ok ▸ go ok⟩⟩

/-- A lifted recorder step whose facts give the post and the value `x` reads as the pure stock program `x`. -/
theorem lift_at {α β : Type} {w : Word → UInt64} (base : BaseWords w) {s : Builder} {t : Transcript}
    (ht : Ready t s) {f : Build α} {B : α → Builder → Prop} {P : (Word → UInt64) → α → Prop} (hf : Checked s f B P)
    {v : α → β} {x : β} {pre : Prop} {post : α → Prop} (read : ∀ a, pre → P w a → post a ∧ v a = x) :
    CheckedAtU w s t (liftM f) (Pure.pure x) v B pre post := by
  constructor
  intro a u d run
  change (f.run s).bind (fun (y, b) => some ((y, t), b)) = _ at run
  obtain ⟨⟨y, e⟩, he, eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  obtain ⟨hd, sd, ha, law⟩ := hf.check he
  refine ⟨hd, sd, ht.grow sd, ha, fun sat => ?_⟩
  obtain ⟨back, hp⟩ := law w base sat
  refine ⟨back, fun ok => ?_⟩
  obtain ⟨hpost, hv⟩ := read _ ok hp
  rw [← hv]
  exact ⟨hpost, FrontRunU.pure w t _⟩

/-- One step of the loop of `sampleWindows`. -/
def sampleStep (first : Val) (level : Universal.Whir.Level) (x : Val × Nat) (windows : List (List Val)) :
    Walk (ForInStep (List (List Val))) := do
  let sample ← if x.2 = 0 then pure first else Transcript.switched x.1 (.constant 0) Transcript.sample
  return .yield (← liftM (addWindows (heightsOf level) x.2 sample windows))

theorem sampleWindows_step (first : Val) (level : Universal.Whir.Level) :
    sampleWindows first level =
      forIn level.samples.zipIdx ((heightsOf level).map fun _ => []) (sampleStep first level) := rfl

/-- The stock program of the samples from sample `i` on: the samples of the class that remain, then the indices of
`count` queries from all samples. -/
private def loopProgram (height count samples i : Nat) (Ns : List Nat) : VerifierProgram (List Nat) := do
  let rest ← VerifierProgram.sampleChallenges (samples - i)
  return stockIndices height count (Ns ++ rest.map eToNat)

/-- The windows of the class's height after the samples `Ns` read as their stock indices. -/
private def WindowsRead (w : Word → UInt64) (level : Universal.Whir.Level) (height i : Nat) (Ns : List Nat)
    (windows : List (List Val)) : Prop :=
  windows.length = level.counts.length ∧ (windows.getD (height - level.height.low) []).map (eval w) =
    (stockIndices height (min (i * (192 / height)) (level.counts.getD (height - level.height.low) 0)) Ns).map eOfNat

private theorem count_le_samples {height count : Nat} (hw : 0 < 192 / height) :
    count ≤ sampleCount height count * (192 / height) := by
  unfold sampleCount
  generalize 192 / height = W at hw ⊢
  have h₁ := Nat.div_add_mod (count + W - 1) W
  have h₂ := Nat.mod_lt (count + W - 1) hw
  rw [Nat.mul_comm]
  generalize (count + W - 1) / W = q at h₁ ⊢
  generalize (count + W - 1) % W = r at h₁ h₂
  omega

/-- The base of the loop: the slots read as the stock indices of the samples. -/
private theorem slots_at {w : Word → UInt64} (base : BaseWords w) {level : Universal.Whir.Level}
    {height count : Nat} (shape : QueriesShape level height count) {i : Nat} {Ns : List Nat}
    (enough : sampleCount height count ≤ i) {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (hlevel : QueriesBound level s) {windows : List (List Val)} (hw : ∀ ws ∈ windows, ListBound ws s) :
    CheckedAtU w s t (liftM (slotsOf level windows)) (loopProgram height count (sampleCount height count) i Ns)
      (readIndices w count) (fun positions b => ListBound positions b ∧ positions.length = level.queries.length)
      (QueriesRead w level height (sampleCount height count) count ∧ WindowsRead w level height i Ns windows)
      (fun positions => positions.map (eval w) =
          (slotIndices level.queries.length (readIndices w count positions)).map eOfNat ∧
        ∀ x ∈ readIndices w count positions, x < 2 ^ height) := by
  have hw0 : 0 < 192 / height := Nat.div_pos (by have := shape.fits.2; omega) shape.fits.1
  have program : loopProgram height count (sampleCount height count) i Ns =
      Pure.pure (stockIndices height count Ns) := by
    unfold loopProgram
    rw [Nat.sub_eq_zero_of_le enough]
    show VerifierProgram.ret (stockIndices height count (Ns ++ [])) = _
    rw [List.append_nil]
    rfl
  rw [program]
  have q1 : 1 ≤ level.queries.length := shape.positive.trans_le shape.queries
  refine lift_at base ht ((slotsOf_checked hs hlevel.1 hlevel.2.2 hw).imp
    (fun _ _ _ _ ⟨hb, hl⟩ => ⟨hb, hl.trans (Nat.max_eq_right q1)⟩) fun _ _ _ h => h)
    fun positions ⟨reads, wins⟩ slotRead => ?_
  let xs := stockIndices height count Ns
  have hc : count ≤ level.counts.getD (height - level.height.low) 0 := shape.counts
  have klt : (height - level.height.low) < level.counts.length := by
    by_contra h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hc
    have := shape.positive
    simp at hc
    omega
  have fits : count ≤ min (i * (192 / height)) (level.counts.getD (height - level.height.low) 0) :=
    Nat.le_min.mpr ⟨(count_le_samples hw0).trans (Nat.mul_le_mul_right _ enough), hc⟩
  have xlen : xs.length = count := stockIndices_length _ _ _
  have hq := shape.queries
  have hpos := shape.positive
  have window (j : Nat) (hj : j < count) :
      eval w ((windows.getD (height - level.height.low) []).getD j (.constant 0)) = eOfNat (xs[j]'(xlen ▸ hj)) := by
    have len := congrArg List.length wins.2
    simp only [List.length_map, stockIndices_length] at len
    have hjl : j < (windows.getD (height - level.height.low) []).length := by omega
    have e := List.getElem_of_eq wins.2 (i := j) (by simpa using hjl)
    rw [List.getD_eq_getElem?_getD (l := windows.getD _ []), List.getElem?_eq_getElem hjl, Option.getD_some]
    simpa [xs, stockIndices] using e
  have key : positions.map (eval w) = (slotIndices level.queries.length xs).map eOfNat := by
    rw [slotRead height count reads.height (by rw [wins.1]; exact klt) reads.queries, Nat.max_eq_right q1]
    refine List.ext_getElem (by simp [slotIndices, xlen]; omega) fun j h₁ h₂ => ?_
    simp only [List.length_map, List.length_range] at h₁
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    unfold slotIndices
    split
    · rename_i hj
      rw [window j hj, List.getElem_append_left (by omega)]
    · rename_i hj
      rw [window 0 shape.positive, List.getElem_append_right (by omega), List.getElem_replicate,
        List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have indices : readIndices w count positions = xs := by
    have taken := congrArg (List.take count) key
    rw [← List.map_take, ← List.map_take, slotIndices, List.take_append_of_le_length (by omega),
      List.take_of_length_le (l := xs) (by omega)] at taken
    rw [readIndices, show (fun q => eToNat (eval w q)) = eToNat ∘ eval w from rfl, ← List.map_map, taken,
      List.map_map]
    conv_rhs => rw [← List.map_id xs]
    refine List.map_congr_left fun x hx => ?_
    exact eToNat_eOfNat ((stockIndices_lt x hx).trans_le (Nat.pow_le_pow_right (by decide) shape.fits.2))
  rw [indices]
  exact ⟨⟨key, stockIndices_lt⟩, rfl⟩

private theorem loopProgram_step {height count S i : Nat} {Ns : List Nat} (hNs : Ns.length = i)
    (hS : count ≤ S * (192 / height)) :
    ((if i < S then VerifierProgram.sampleChallenge else Pure.pure 0) >>= fun e =>
        (Pure.pure () : VerifierProgram Unit) >>= fun _ => loopProgram height count S (i + 1) (Ns ++ [eToNat e])) =
      loopProgram height count S i Ns := by
  unfold loopProgram
  split
  · rename_i lt
    rw [show S - i = S - (i + 1) + 1 by omega, VerifierProgram.sampleChallenges, program_bind_assoc]
    congr 1
    funext e
    show VerifierProgram.sampleChallenges (S - (i + 1)) >>= _ = _
    rw [program_bind_assoc]
    congr 1
    funext rest
    simp only [List.append_assoc, List.singleton_append]
    rfl
  · rename_i ge
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)]
    show VerifierProgram.ret (stockIndices height count ((Ns ++ [eToNat 0]) ++ [])) =
      VerifierProgram.ret (stockIndices height count (Ns ++ []))
    rw [List.append_nil, List.append_nil, stockIndices_append (hNs ▸ hS.trans (Nat.mul_le_mul_right _ (by omega)))]

/-- The windows of the class's height after one more sample. -/
private theorem windowsRead_step {w : Word → UInt64} {level : Universal.Whir.Level} {height count i : Nat}
    {Ns : List Nat} {windows ws' : List (List Val)} (shape : QueriesShape level height count)
    (low : level.height.low ≤ height) (hNs : Ns.length = i) {sample : Val}
    (wr : WindowsRead w level height i Ns windows)
    (read : List.Forall₂ (fun (x : ((Nat × Nat) × Nat × Nat) × List Val) ws => x.1.1.1 ≤ 64 →
        ws.map (eval w) = x.2.map (eval w) ++ (List.range (x.1.2.2 - x.1.2.1)).map fun c =>
          eOfNat ((eToNat (eval w sample) >>> (c * x.1.1.1)) % 2 ^ x.1.1.1))
      (((heightsOf level).zip (slotsAt (heightsOf level) i)).zip windows) ws') :
    WindowsRead w level height (i + 1) (Ns ++ [eToNat (eval w sample)]) ws' := by
  have hc : count ≤ level.counts.getD (height - level.height.low) 0 := shape.counts
  have klt : height - level.height.low < level.counts.length := by
    by_contra h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hc
    have := shape.positive
    simp at hc
    omega
  have hlen : (((heightsOf level).zip (slotsAt (heightsOf level) i)).zip windows).length =
      level.counts.length := by
    simp [heightsOf, slotsAt, wr.1]
  obtain ⟨len, each⟩ := List.forall₂_iff_get.mp read
  have e := each _ (by rw [hlen]; exact klt) (by rw [← len, hlen]; exact klt)
  simp only [List.get_eq_getElem, List.getElem_zip, heightsOf, slotsAt, List.getElem_map, List.getElem_range',
    Nat.one_mul, Nat.add_sub_cancel' low] at e
  refine ⟨by rw [← len, hlen], ?_⟩
  have kw : height - level.height.low < windows.length := by rw [wr.1]; exact klt
  have kw' : height - level.height.low < ws'.length := by rw [← len, hlen]; exact klt
  have before := wr.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem kw, Option.getD_some] at before
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem kw', Option.getD_some, e shape.fits.2, before,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem klt, Option.getD_some, stockIndices_snoc hNs,
    List.map_append, List.map_map]
  rfl

/-- The samples after the first: the samples of the class read as the stock challenges, the later ones as zero, and
the windows of the class's height as the stock indices of all samples so far. -/
private theorem loop_at {w : Word → UInt64} (base : BaseWords w) (first : Val) {level : Universal.Whir.Level}
    {height count : Nat} (shape : QueriesShape level height count) (n : Nat) :
    ∀ (i : Nat), level.samples.length - i = n → ∀ (windows : List (List Val)) (Ns : List Nat) {s : Builder}
      {t : Transcript}, 0 < i → Ns.length = i → Allocated s → Ready t s → QueriesBound level s →
      (∀ ws ∈ windows, ListBound ws s) →
      CheckedAtU w s t (forIn (level.samples.zipIdx.drop i) windows (sampleStep first level) >>= fun ws =>
          liftM (slotsOf level ws))
        (loopProgram height count (sampleCount height count) i Ns) (readIndices w count)
        (fun positions b => ListBound positions b ∧ positions.length = level.queries.length)
        (QueriesRead w level height (sampleCount height count) count ∧ WindowsRead w level height i Ns windows)
        (fun positions => positions.map (eval w) =
            (slotIndices level.queries.length (readIndices w count positions)).map eOfNat ∧
          ∀ x ∈ readIndices w count positions, x < 2 ^ height) := by
  induction n with
  | zero =>
    intro i hn windows Ns s t hi hNs hs ht hlevel hw
    rw [List.drop_eq_nil_of_le (by simp; omega), List.forIn_nil, pure_bind]
    exact slots_at base shape (shape.samples.trans (by omega)) hs ht hlevel hw
  | succ n ih =>
    intro i hn windows Ns s t hi hNs hs ht hlevel hw
    have lt : i < level.samples.length := by omega
    rw [List.drop_eq_getElem_cons (by simpa using lt), List.forIn_cons]
    simp only [List.getElem_zipIdx, Nat.zero_add, sampleStep, hi.ne', ↓reduceIte, bind_assoc, pure_bind]
    have hw0 : 0 < 192 / height := Nat.div_pos (by have := shape.fits.2; omega) shape.fits.1
    have hsel : ValBound level.samples[i] s := hlevel.2.1 _ (List.getElem_mem lt)
    let P := QueriesRead w level height (sampleCount height count) count ∧ WindowsRead w level height i Ns windows
    have mask (h : P) : eval w level.samples[i] = if i < sampleCount height count then 1 else 0 := by
      have m := List.getElem_of_eq h.1.samples (i := i) (by simpa using lt)
      simpa using m
    have sample (t' : Transcript) (ht' : Ready t' s) :
        CheckedAtU w s t' Transcript.sample VerifierProgram.sampleChallenge (eval w) ValBound P (fun _ => True) :=
      (CheckedWalk.ofStage (sample_stage hs ht'.1) (p := fun _ => VerifierProgram.sampleChallenge)
        (v := fun w => eval w) fun w h => sample_stock w h.zero h.one).atU KeepsUnits.sample w base P
    have head := ((switched_at MuxChecked.val base hs ht hsel (keep := Val.constant 0) (constant_bound 0 s)
      (post := fun _ => True) (sample t ht) (sample _ ht)).weaken (pre' := P)
        fun h => ⟨h, by rw [mask h]; split <;> simp⟩).program
      (p' := if i < sampleCount height count then VerifierProgram.sampleChallenge else Pure.pure 0)
      fun h => by rw [mask h, eval_constant]; split <;> simp
    rw [← loopProgram_step hNs (count_le_samples hw0)]
    refine head.bind fun smp u b hb sb hu hsmp => ?_
    refine (lift_at base hu (addWindows_checked hb (heightsOf level) i hsmp fun ws h => listBound_grow (hw ws h) sb)
      (v := fun _ => ()) (x := ())
      (post := fun ws' => WindowsRead w level height (i + 1) (Ns ++ [eToNat (eval w smp)]) ws')
      fun ws' ⟨⟨q, wr⟩, _⟩ read => ⟨?_, rfl⟩).bind fun ws' v d hd bd hv hws' => ?_
    · exact (ih (i + 1) (by omega) ws' (Ns ++ [eToNat (eval w smp)]) (by omega) (by simp [hNs]) hd hv
        ⟨hlevel.1.grow (sb.trans bd), listBound_grow hlevel.2.1 (sb.trans bd), listBound_grow hlevel.2.2 (sb.trans bd)⟩
        hws').weaken fun ⟨⟨⟨q, _⟩, _⟩, wr⟩ => ⟨q, wr⟩
    · exact windowsRead_step shape q.height.1 hNs wr read

/-- At a level that the class has, the query slots read as the stock indices of `sampleQueriesAfter` at the class's
tree height and query count, the slots past the count as copies of slot 0, and each index is below `2^height`. -/
theorem queriesU_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {w : Word → UInt64}
    (base : BaseWords w) {first : Val} (hfirst : ValBound first s) {level : Universal.Whir.Level}
    (hlevel : QueriesBound level s) {height count : Nat} (shape : QueriesShape level height count) :
    CheckedAtU w s t (Universal.Whir.queries first level) (sampleQueriesAfter height count (eval w first))
      (readIndices w count) (fun positions b => ListBound positions b ∧ positions.length = level.queries.length)
      (QueriesRead w level height (sampleCount height count) count)
      (fun positions => positions.map (eval w) =
          (slotIndices level.queries.length (readIndices w count positions)).map eOfNat ∧
        ∀ x ∈ readIndices w count positions, x < 2 ^ height) := by
  have hw0 : 0 < 192 / height := Nat.div_pos (by have := shape.fits.2; omega) shape.fits.1
  have some : 0 < level.samples.length := by
    have le := count_le_samples (count := count) hw0
    have pos := shape.positive
    have ne : sampleCount height count ≠ 0 := fun h => by rw [h, Nat.zero_mul] at le; omega
    exact (Nat.pos_of_ne_zero ne).trans_le shape.samples
  rw [queriesU_eq, sampleWindows_step, ← List.drop_zero (l := level.samples.zipIdx),
    List.drop_eq_getElem_cons (by simpa using some), List.forIn_cons]
  simp only [List.getElem_zipIdx, Nat.zero_add, sampleStep, ↓reduceIte, bind_assoc, pure_bind]
  have program : sampleQueriesAfter height count (eval w first) = (Pure.pure () : VerifierProgram Unit) >>= fun _ =>
      loopProgram height count (sampleCount height count) 1 [eToNat (eval w first)] := rfl
  rw [program]
  have start : WindowsRead w level height 0 [] ((heightsOf level).map fun _ => []) := by
    refine ⟨by simp [heightsOf], ?_⟩
    simp only [List.map_const', List.getD_eq_getElem?_getD, List.getElem?_replicate, Nat.zero_mul, Nat.zero_min,
      stockIndices, List.range_zero, List.map_nil]
    split <;> rfl
  refine (lift_at base ht (addWindows_checked hs (heightsOf level) 0 hfirst fun ws h => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact fun _ h => nomatch h)
    (v := fun _ => ()) (x := ())
    (post := fun ws => WindowsRead w level height 1 [eToNat (eval w first)] ws)
    fun ws q read => ⟨windowsRead_step shape q.height.1 rfl start read, rfl⟩).bind
    fun ws u b hb sb hu hws => ?_
  exact (loop_at base first shape _ 1 rfl ws [eToNat (eval w first)] (by omega) rfl hb hu
    ⟨hlevel.1.grow sb, listBound_grow hlevel.2.1 sb, listBound_grow hlevel.2.2 sb⟩ hws).weaken
    fun ⟨q, wr⟩ => ⟨q, wr⟩

/-- The samples after the first of a level that the class does not have: each sample mask reads zero, so the samples
read no proof word. -/
private theorem loopOff_at {w : Word → UInt64} (base : BaseWords w) (first : Val) {level : Universal.Whir.Level}
    (hq : 0 < level.queries.length) {β : Type} (y : β) (n : Nat) :
    ∀ (i : Nat), level.samples.length - i = n → ∀ (windows : List (List Val)) {s : Builder} {t : Transcript},
      0 < i → Allocated s → Ready t s → QueriesBound level s → (∀ ws ∈ windows, ListBound ws s) →
      CheckedAtU w s t (forIn (level.samples.zipIdx.drop i) windows (sampleStep first level) >>= fun ws =>
          liftM (slotsOf level ws))
        (Pure.pure y) (fun _ => y) (fun positions b => ListBound positions b ∧ positions.length = level.queries.length)
        (∀ sel ∈ level.samples, eval w sel = 0) (fun _ => True) := by
  induction n with
  | zero =>
    intro i hn windows s t hi hs ht hlevel hw
    rw [List.drop_eq_nil_of_le (by simp; omega), List.forIn_nil, pure_bind]
    exact lift_at base ht ((slotsOf_checked hs hlevel.1 hlevel.2.2 hw).imp
      (fun _ _ _ _ ⟨hb, hl⟩ => ⟨hb, hl.trans (Nat.max_eq_right hq)⟩) fun _ _ _ h => h) fun _ _ _ => ⟨trivial, rfl⟩
  | succ n ih =>
    intro i hn windows s t hi hs ht hlevel hw
    have lt : i < level.samples.length := by omega
    rw [List.drop_eq_getElem_cons (by simpa using lt), List.forIn_cons]
    simp only [List.getElem_zipIdx, Nat.zero_add, sampleStep, hi.ne', ↓reduceIte, bind_assoc, pure_bind]
    have hsel : ValBound level.samples[i] s := hlevel.2.1 _ (List.getElem_mem lt)
    let P := ∀ sel ∈ level.samples, eval w sel = 0
    have sample (t' : Transcript) (ht' : Ready t' s) :
        CheckedAtU w s t' Transcript.sample VerifierProgram.sampleChallenge (eval w) ValBound P (fun _ => True) :=
      (CheckedWalk.ofStage (sample_stage hs ht'.1) (p := fun _ => VerifierProgram.sampleChallenge)
        (v := fun w => eval w) fun w h => sample_stock w h.zero h.one).atU KeepsUnits.sample w base P
    have head := ((switched_at MuxChecked.val base hs ht hsel (keep := Val.constant 0) (constant_bound 0 s)
      (post := fun _ => True) (sample t ht) (sample _ ht)).weaken (pre' := P)
        fun h => ⟨h, .inl (h _ (List.getElem_mem lt))⟩).program (p' := Pure.pure 0)
      fun h => by rw [h _ (List.getElem_mem lt), eval_constant]; simp
    refine (head.bind (k := fun _ => (Pure.pure () : VerifierProgram Unit) >>= fun _ => Pure.pure y)
      fun smp u b hb sb hu hsmp => (lift_at base hu
      (addWindows_checked hb (heightsOf level) i hsmp fun ws h => listBound_grow (hw ws h) sb)
      (v := fun _ => ()) (x := ()) (post := fun _ => True) fun _ _ _ => ⟨trivial, rfl⟩).bind
      fun ws' v d hd bd hv hws' => ?_).program fun _ => rfl
    exact (ih (i + 1) (by omega) ws' (by omega) hd hv
      ⟨hlevel.1.grow (sb.trans bd), listBound_grow hlevel.2.1 (sb.trans bd), listBound_grow hlevel.2.2 (sb.trans bd)⟩
      hws').weaken fun ⟨⟨h, _⟩, _⟩ => h

/-- At a level that the class does not have, each sample mask reads zero and the queries read no proof word. -/
theorem queriesU_at_off {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {w : Word → UInt64}
    (base : BaseWords w) {first : Val} (hfirst : ValBound first s) {level : Universal.Whir.Level}
    (hlevel : QueriesBound level s) (hq : 0 < level.queries.length) {β : Type} (y : β) :
    CheckedAtU w s t (Universal.Whir.queries first level) (pure y) (fun _ => y)
      (fun positions b => ListBound positions b ∧ positions.length = level.queries.length)
      (∀ sel ∈ level.samples, eval w sel = 0) (fun _ => True) := by
  have init : ∀ ws ∈ (heightsOf level).map fun _ => [], ListBound ws s := fun ws h => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact fun _ h => nomatch h
  rw [queriesU_eq, sampleWindows_step]
  by_cases some : 0 < level.samples.length
  · rw [← List.drop_zero (l := level.samples.zipIdx), List.drop_eq_getElem_cons (by simpa using some),
      List.forIn_cons]
    simp only [List.getElem_zipIdx, Nat.zero_add, sampleStep, ↓reduceIte, bind_assoc, pure_bind]
    refine ((lift_at base ht (addWindows_checked hs (heightsOf level) 0 hfirst init) (v := fun _ => ()) (x := ())
      (post := fun _ => True) fun _ _ _ => ⟨trivial, rfl⟩).bind
      (k := fun _ => (Pure.pure () : VerifierProgram Unit) >>= fun _ => Pure.pure y)
      fun ws u b hb sb hu hws => ?_).program fun _ => rfl
    exact (loopOff_at base first hq y _ 1 rfl ws (by omega) hb hu
      ⟨hlevel.1.grow sb, listBound_grow hlevel.2.1 sb, listBound_grow hlevel.2.2 sb⟩ hws).weaken fun ⟨h, _⟩ => h
  · rw [List.eq_nil_of_length_eq_zero (show level.samples.zipIdx.length = 0 by rw [List.length_zipIdx]; omega),
      List.forIn_nil, pure_bind]
    exact lift_at base ht ((slotsOf_checked hs hlevel.1 hlevel.2.2 init).imp
      (fun _ _ _ _ ⟨hb, hl⟩ => ⟨hb, hl.trans (Nat.max_eq_right hq)⟩) fun _ _ _ h => h) fun _ _ _ => ⟨trivial, rfl⟩

end VerifierCircuit.Proof
