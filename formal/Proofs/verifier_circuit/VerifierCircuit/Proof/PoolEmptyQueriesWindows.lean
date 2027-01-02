module

public import VerifierCircuit.Proof.PoolEmptyQueriesValues
import VerifierCircuit.Proof.WhirQueriesUWindows

/-! # The windows of the query samples at the recorded values

Each window that `addWindows` adds packs bits of a sample, and the bits gadget records the bits of the limb, so at the
recorded values each window of `depth ≤ 64` bits reads as an integer below `2 ^ depth` (`WindowsAt`). With one tree
height the window packs its bits. With several the window is `(P_(a + d) + P_a) x^(-a)` of the prefix packs, which
reads as the bits of the integer of all the bits (`prefixPack_window`). The value of the sample does not matter. The
loop over the samples keeps the values (`sampleWindows_kept`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

-- `KeptRun` stays folded, so that a term of it is not applied to its implicit arguments.
attribute [local irreducible] KeptRun

/-- `v` reads at `w` as an integer below `2 ^ height`. -/
def ReadsBelow (w : Word → UInt64) (height : Nat) (v : Val) : Prop := ∃ x, x < 2 ^ height ∧ eval w v = eOfNat x

/-- A bounded value that reads below `2 ^ height` at the recorded values of `s` does so at each assignment that agrees
with `s`. -/
theorem ReadsBelow.agrees {s : Builder} {w : Word → UInt64} {height : Nat} {v : Val} (h : ReadsBelow (hints s) height v)
    (hv : ValBound v s) (hw : Agrees w s) : ReadsBelow w height v := by
  rw [ReadsBelow, eval_agrees hv hw]
  exact h

/-- The windows `ws` of the tree height `depth` are bounded by `s` and, where `depth` fits a word, read at the
recorded values of `s` as integers below `2 ^ depth`. -/
def WindowsAt (s : Builder) (depth : Nat) (ws : List Val) : Prop :=
  ListBound ws s ∧ (depth ≤ 64 → ∀ v ∈ ws, ReadsBelow (hints s) depth v)

/-- The windows of `s` stay windows in each builder that keeps the values of `s`. -/
theorem WindowsAt.keep {s t : Builder} {depth : Nat} {ws : List Val} (h : WindowsAt s depth ws) (k : Keeps s t) :
    WindowsAt t depth ws :=
  ⟨listBound_grow h.1 k.size, fun hd v hv => (h.2 hd v hv).agrees (h.1 v hv) k.hints⟩

private theorem bits_keep {s t : Builder} {ids : List Word} (h : ∀ j ∈ ids, j < s.values.size ∧ IsBit ⟨hints s j⟩)
    (k : Keeps s t) : ∀ j ∈ ids, j < t.values.size ∧ IsBit ⟨hints t j⟩ := fun j hj =>
  ⟨(h j hj).1.trans_le k.size, by rw [hints, k.values j (h j hj).1]; exact (h j hj).2⟩

private theorem bitE_bitsNat (B : List Bool) :
    B.map bitE = (List.range B.length).map fun j => if (bitsNat B).testBit j then 1 else 0 := by
  refine List.ext_getElem (by simp) fun j h _ => ?_
  have hj : j < B.length := by simpa using h
  have bit := bitsNat_bit B j
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at bit
  simp only [List.getElem_map, List.getElem_range, Nat.testBit_eq_decide_div_mod_eq, bit]
  cases B[j] <;> rfl

/-- A window reads as an integer below `2 ^ depth`, where the bits read as bits and, with several tree heights, the
prefix packs read as `P_t` of an integer up to the end of the window. -/
private theorem windowAt_value {s : Builder} (hs : Allocated s) (heights : List (Nat × Nat)) {ids : List Word}
    (hids : ∀ j ∈ ids, j < s.values.size ∧ IsBit ⟨hints s j⟩) {p : Array Val} (hp : ListBound p.toList s)
    (a depth : Nat) (single : heights.length = 1 → depth ≤ 64)
    (packs : heights.length ≠ 1 → ∃ N m, a + depth ≤ m ∧
      p.toList.map (eval (hints s)) = (List.range (m + 1)).map (prefixPack N)) :
    Replay s (windowAt heights (ids.map Val.ofWord) p a depth) fun v t => ValBound v t ∧
      (depth ≤ 64 → ReadsBelow (hints t) depth v) := by
  unfold windowAt
  split
  · rename_i one
    have hd := single one
    rw [← List.map_drop, ← List.map_take]
    refine (pack_value hs _ 0 (by simp; omega) fun v hv => ?_).imp fun v t ht st ⟨hb, read⟩ => ⟨hb, fun _ => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      exact ofWord_bound hs (hids j (List.mem_of_mem_drop (List.mem_of_mem_take hj))).1
    · let sub := (ids.drop a).take depth
      have ok : ∀ i ∈ sub, IsBit ⟨hints t i⟩ := fun i hi =>
        (bits_keep hids st.keeps i (List.mem_of_mem_drop (List.mem_of_mem_take hi))).2
      refine ⟨bitsNat (sub.map (hints t · == 1)) * 2 ^ 0, ?_, ?_⟩
      · rw [Nat.pow_zero, Nat.mul_one]
        exact (bitsNat_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by simp [sub]))
      · rw [read (hints t) fun _ _ => rfl, packed_bits (hints t) ⟨ht.zero, ht.one⟩ sub 0 (by simp [sub]; omega) ok]
        rfl
  · rename_i several
    refine (add_value hs _ _ (getElem!_bound hp _) (getElem!_bound hp _)).bind fun x t ht st hx => ?_
    refine (mul_value ht x _ hx.1 (constant_bound _ t)).imp fun v u _ tu hm => ⟨hm.1, fun hd => ?_⟩
    obtain ⟨N, m, fits, packsRead⟩ := packs several
    have su : Agrees (hints u) s := st.agrees (tu.agrees fun _ _ => rfl)
    refine ⟨(N >>> a) % 2 ^ depth, Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
    rw [hm.2 _ fun _ _ => rfl, hx.2 _ (tu.agrees fun _ _ => rfl), eval_constant, eval_agrees (getElem!_bound hp _) su,
      eval_agrees (getElem!_bound hp _) su, getElem!_eval packsRead (by omega), getElem!_eval packsRead (by omega),
      prefixPack_window N a hd]

/-- The windows that one sample adds at each tree height, from its bits and its prefix packs. -/
private theorem windowsMap_value {s : Builder} (hs : Allocated s) (heights : List (Nat × Nat)) (i : Nat)
    {windows : List (List Val)} (hw : List.Forall₂ (fun h ws => WindowsAt s h.1 ws) heights windows)
    (single : heights.length = 1 → ∀ h ∈ heights, h.1 ≤ 64) {ids : List Word}
    (hids : ∀ j ∈ ids, j < s.values.size ∧ IsBit ⟨hints s j⟩) {p : Array Val} (hp : ListBound p.toList s)
    (packs : heights.length ≠ 1 → ∃ N,
      p.toList.map (eval (hints s)) = (List.range (stopAt heights i + 1)).map (prefixPack N)) :
    Replay s (((heights.zip (slotsAt heights i)).zip windows).mapM fun (((depth, _), start, stop), ws) => do
        return ws ++ (← (List.range (stop - start)).mapM fun c =>
          windowAt heights (ids.map Val.ofWord) p (c * depth) depth))
      fun out t => List.Forall₂ (fun h ws => WindowsAt t h.1 ws) heights out := by
  have slots : (slotsAt heights i).length = heights.length := by simp [slotsAt]
  have lengths : heights.length = windows.length := hw.length_eq
  have fst : ((heights.zip (slotsAt heights i)).zip windows).map (·.1.1) = heights := by
    rw [show (fun x : ((Nat × Nat) × Nat × Nat) × List Val => x.1.1) = Prod.fst ∘ Prod.fst from rfl, ← List.map_map,
      List.map_fst_zip (by simp [slots, lengths]), List.map_fst_zip (by omega)]
  have snd : ((heights.zip (slotsAt heights i)).zip windows).map (·.2) = windows :=
    List.map_snd_zip (by simp [slots, lengths])
  have inputs := List.forall₂_same.mp (List.forall₂_map_right_iff.mp (List.forall₂_map_left_iff.mp
    ((congrArg₂ (List.Forall₂ fun h ws => WindowsAt s h.1 ws) fst snd).mpr hw)))
  refine (Replay.mapM_extends (P := fun x y t => WindowsAt t x.1.1.1 y)
    (fun {x _ _ _} (h : WindowsAt _ x.1.1.1 _) e => h.keep e.keeps) ((heights.zip (slotsAt heights i)).zip windows) hs
    fun x hx t ht st => ?_).imp fun out t _ _ h => by rw [← fst]; exact List.forall₂_map_left_iff.mpr h
  obtain ⟨⟨⟨depth, count⟩, start, stop⟩, ws⟩ := x
  have fit := slots_fit (List.of_mem_zip hx).1
  have hws := (inputs _ hx).keep st.keeps
  have one (h : heights.length = 1) : depth ≤ 64 := single h _ (List.of_mem_zip (List.of_mem_zip hx).1).1
  dsimp only at fit hws ⊢
  refine (Replay.mapM_extends (P := fun _ v u => ValBound v u ∧ (depth ≤ 64 → ReadsBelow (hints u) depth v))
    (fun h e => ⟨h.1.lift e, fun hd => (h.2 hd).agrees h.1 (e.agrees fun _ _ => rfl)⟩) (List.range (stop - start)) ht
    fun c hc u hu tu => windowAt_value hu heights (bits_keep hids (st.trans tu).keeps)
      (listBound_grow hp (st.trans tu).size) _ _ one fun several => ?_).bind
    fun l u hu tu hl => Replay.pure hu ⟨fun v hv => ?_, fun hd v hv => ?_⟩
  · obtain ⟨N, read⟩ := packs several
    refine ⟨N, stopAt heights i, ?_, ?_⟩
    · have := Nat.mul_le_mul_right depth (List.mem_range.mp hc)
      rw [Nat.succ_mul] at this
      omega
    · rw [← read]
      exact List.map_congr_left fun v hv => eval_agrees (hp v hv) ((st.trans tu).agrees fun _ _ => rfl)
  · rcases List.mem_append.mp hv with hv | hv
    · exact (hws.1 v hv).lift tu
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (hl.get (by rw [hl.length_eq]; exact hk) hk).1
  · rcases List.mem_append.mp hv with hv | hv
    · exact (hws.2 hd v hv).agrees (hws.1 v hv) (tu.agrees fun _ _ => rfl)
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (hl.get (by rw [hl.length_eq]; exact hk) hk).2 hd

/-- Each successful run of `addWindows` keeps the values and the windows of each tree height. The sample needs no
bound, since a run reads the limbs whose bits it takes. -/
theorem addWindows_kept {s : Builder} (hs : Allocated s) (heights : List (Nat × Nat)) (i : Nat) (sample : Val)
    {windows : List (List Val)} (hw : List.Forall₂ (fun h ws => WindowsAt s h.1 ws) heights windows)
    (single : heights.length = 1 → ∀ h ∈ heights, h.1 ≤ 64) :
    KeptRun s (addWindows heights i sample windows) fun out t => Allocated t ∧
      List.Forall₂ (fun h ws => WindowsAt t h.1 ws) heights out := by
  unfold addWindows
  refine (KeptRun.ofAllocated (limbs_ports (inv := allocatedKept) sample) hs).bind fun ws b sb hb => ?_
  refine (bitsMap_kept _ hb).bind fun ys c bc ⟨hc, ids, hflat, len, hids⟩ => ?_
  have stop : stopAt heights i ≤ ids.length := by
    have := stopAt_le heights i
    have take : (ws.toList.take ((stopAt heights i + 63) / 64)).length = min ((stopAt heights i + 63) / 64) 3 := by
      simp
    rw [len, take]
    omega
  have hwc := hw.imp fun _ _ h => (h.keep sb).keep bc
  dsimp only
  rw [hflat]
  split
  · rename_i several
    have bound : ListBound ((ids.map Val.ofWord).take (stopAt heights i)) c := fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hv)
      exact ofWord_bound hc (hids j hj).1
    refine (KeptRun.ofReplayAllocated (prefixPacks_value hc bound)).bind fun p d cd ⟨hd, hp, packs⟩ => ?_
    have bits : ∀ j ∈ ids.take (stopAt heights i), IsBit ⟨hints d j⟩ := fun j hj =>
      (bits_keep hids cd j (List.mem_of_mem_take hj)).2
    have taken : ((ids.map Val.ofWord).take (stopAt heights i)).length = stopAt heights i := by simp; omega
    have read := packs (hints d) (fun _ _ => rfl) (bitsNat ((ids.take (stopAt heights i)).map (hints d · == 1))) (by
      rw [← List.map_take, bits_eval (hints d) hd.zero _ bits, bitE_bitsNat]
      simp only [List.length_map])
    rw [taken] at read
    exact KeptRun.ofReplayAllocated (windowsMap_value hd heights i (hwc.imp fun _ _ h => h.keep cd) single
      (bits_keep hids cd) hp fun _ => ⟨_, read⟩) |>.imp fun _ _ _ h => h
  · rw [pure_bind]
    refine KeptRun.ofReplayAllocated (windowsMap_value hc heights i hwc single hids
      (fun v hv => by simp at hv; exact hv ▸ constant_bound 0 c) fun several => ?_) |>.imp fun _ _ _ h => h
    obtain rfl : heights = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨0, by simp [stopAt, prefixPack]⟩

/-- A loop of a walk keeps the values where its body yields and keeps an invariant. -/
private theorem kept_forIn {α β : Type} {f : α → β → Walk (ForInStep β)} {P : β → Builder → Prop} :
    ∀ (xs : List α) {s : Builder} {t : Transcript} {b : β}, P b s →
      (∀ x ∈ xs, ∀ c u q, P c q → KeptRun q ((f x c).run u) fun r d => ∃ c', r.1 = .yield c' ∧ P c' d) →
      KeptRun s ((forIn xs b f).run t) fun r d => P r.1 d
  | [], _, _, _, hb, _ => KeptRun.pure hb
  | x :: xs, _, t, b, hb, step => by
    rw [List.forIn_cons, StateT.run_bind]
    refine (step x List.mem_cons_self b t _ hb).bind fun r q _ ⟨c, hr, hc⟩ => ?_
    obtain ⟨r, u⟩ := r
    dsimp only at hr
    subst hr
    exact kept_forIn xs hc fun y hy => step y (List.mem_cons_of_mem _ hy)

/-- Each successful run of the loop over the samples keeps the values and ends with the windows of each tree height.
A switched sample keeps the allocation, and its value does not matter. -/
theorem sampleWindows_kept {s : Builder} (hs : Allocated s) (first : Val) (level : Universal.Whir.Level)
    (single : (heightsOf level).length = 1 → ∀ h ∈ heightsOf level, h.1 ≤ 64) (t : Transcript) :
    KeptRun s ((sampleWindows first level).run t) fun r b => Allocated b ∧
      List.Forall₂ (fun h ws => WindowsAt b h.1 ws) (heightsOf level) r.1 := by
  have empty : List.Forall₂ (fun h ws => WindowsAt s h.1 ws) (heightsOf level) ((heightsOf level).map fun _ => []) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ => ⟨by simp [ListBound], by simp⟩)
  unfold sampleWindows
  refine kept_forIn (P := fun windows b => Allocated b ∧
    List.Forall₂ (fun h ws => WindowsAt b h.1 ws) (heightsOf level) windows) level.samples.zipIdx ⟨hs, empty⟩
    fun ⟨sel, i⟩ _ windows u q ⟨hq, hw⟩ => ?_
  have tail (sample : Val) (v : Transcript) (d : Builder) (qd : Keeps q d) (hd : Allocated d) :
      KeptRun d ((do
        let l ← liftM (addWindows (heightsOf level) i sample windows)
        pure (ForInStep.yield l) : Walk _).run v) fun r e => ∃ c, r.1 = .yield c ∧ Allocated e ∧
          List.Forall₂ (fun h ws => WindowsAt e h.1 ws) (heightsOf level) c := by
    rw [StateT.run_bind]
    exact (KeptRun.lift (addWindows_kept hd _ i sample (hw.imp fun _ _ h => h.keep qd) single)).bind
      fun r _ _ ⟨_, he, hl⟩ => KeptRun.pure ⟨r.1, rfl, he, hl⟩
  dsimp only
  split
  · rw [pure_bind]
    exact tail first u q (Keeps.refl q) hq
  · rw [StateT.run_bind]
    exact (KeptRun.ofAllocated (switched_ports (inv := allocatedKept) sel _ (sample_ports (inv := allocatedKept))
      (fun a => Mux.val_ports (inv := allocatedKept) a sel _) u) hq).bind fun r d qd hd => tail r.1 r.2 d qd hd

end VerifierCircuit.Proof
