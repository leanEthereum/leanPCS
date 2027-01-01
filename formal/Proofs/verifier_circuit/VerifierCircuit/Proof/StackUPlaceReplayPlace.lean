module

public import VerifierCircuit.Proof.StackUPlaceReplayGroup
import VerifierCircuit.Proof.StackUPlaceSteps
import Mathlib.Data.List.SplitBy
import Batteries.Control.Lemmas

/-! # The honest places of the blocks of a cube

`Placements.place` records for any hints where each run of blocks of one kappa fits its cube (`RunFits`), and its
checks hold where the windows above, the steps and the block powers read their honest values (`place_honestly`). The
places and groups that it adds fit the cube (`PlaceShape`, `GroupShape`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (gpow)

attribute [local instance] lexOrd

/-- A run of blocks that `Placements.group` places in `top` coordinates. Its kappa has `low ≤ value ≤ high` and a step
that is not the constant 1, so the left side of each check has cells. Its blocks lie at consecutive multiples of
`2^value` from a first index below `2^top`, and `high` with `log2Ceil` of the run length is at most `top`, so that each
candidate is a hint of a number that fits. -/
def GroupFits (kappas : Std.TreeMap Source Kappa) (top : Nat) : List Block → Prop
  | [] => False
  | first :: rest => ∃ kappa, kappas[first.kappa]? = some kappa ∧ kappa.oneHot.low ≤ kappa.oneHot.value ∧
      kappa.oneHot.value ≤ kappa.oneHot.high ∧ kappa.step ≠ .constant 1 ∧
      kappa.oneHot.high + log2Ceil (rest.length + 1) ≤ top ∧ first.index < 2 ^ top ∧
      2 ^ kappa.oneHot.value ∣ first.index ∧
      ∀ j b, (first :: rest)[j]? = some b → b.index = first.index + j * 2 ^ kappa.oneHot.value

/-- A run of blocks of one kappa that `Placements.place` places in `top` coordinates. Each kappa is known, so that the
place of each block has a window above. Each constant power is `x^index`, the value that `exponentBits` and the check
of a group expect. A run of constants has each index below `2^top`, and a run with a power in cells fits a group. -/
structure RunFits (kappas : Std.TreeMap Source Kappa) (top : Nat) (run : List Block) : Prop where
  known : ∀ b ∈ run, ∃ kappa, kappas[b.kappa]? = some kappa
  constants : ∀ b ∈ run, b.power.cells = none → b.power = .constant (gpow b.index)
  fixed : (∀ b ∈ run, b.power.cells = none) → ∀ b ∈ run, b.index < 2 ^ top
  group : (∃ b ∈ run, b.power.cells.isSome) → GroupFits kappas top run

/-- The window above each kappa reads `[k ≥ value]` and its step reads `x^(2^value)` at the value of its one-hot. -/
def KappasHonest (w : Word → UInt64) (P : Placements) : Prop :=
  ∀ (source : Source) (kappa : Kappa) (above : List Val), P.kappas[source]? = some kappa →
    P.aboveWindow[source]? = some above →
    above.map (eval w) = (List.range above.length).map (fun k => if kappa.oneHot.value ≤ k then 1 else 0) ∧
    eval w kappa.step = gpow (2 ^ kappa.oneHot.value)

/-- A group of a cube of `n` coordinates. A window above its kappa covers the point, its low candidate has `n` bits and
its high candidate is empty or has `n + 1` bits. -/
def GroupShape (P : Placements) (n : Nat) (group : Group) : Prop :=
  (∃ above, P.aboveWindow[group.kappa]? = some above ∧ n ≤ above.length) ∧ group.high[0].length = n ∧
    (group.high[1] = [] ∨ group.high[1].length = n + 1)

/-- A place of cube `cube` of `n` coordinates. A fixed place has `n` bits and a window above its kappa that covers the
point. A grouped place names a group of the cube and a kappa with a window above, whose top keeps the window of the
place in the point. -/
def PlaceShape (P : Placements) (cube n : Nat) : Place → Prop
  | .fixed bits kappa => bits.length = n ∧ ∃ above, P.aboveWindow[kappa]? = some above ∧ n ≤ above.length
  | .grouped g kappa window _ => g < (P.groups[cube]?.getD []).length ∧
      (∃ above, P.aboveWindow[kappa]? = some above) ∧ ∃ k, P.kappas[kappa]? = some k ∧ k.oneHot.high + window.length ≤ n

/-- A place keeps its shape where the kappas and the windows above stay and the groups of its cube grow. -/
theorem PlaceShape.mono {P Q : Placements} {cube n : Nat} {place : Place} (h : PlaceShape P cube n place)
    (kappas : Q.kappas = P.kappas) (above : Q.aboveWindow = P.aboveWindow)
    (groups : (P.groups[cube]?.getD []).length ≤ (Q.groups[cube]?.getD []).length) : PlaceShape Q cube n place := by
  cases place with
  | fixed bits kappa => rw [PlaceShape, above]; exact h
  | grouped g kappa window carry =>
    obtain ⟨hg, ha, hk⟩ := h
    exact ⟨Nat.lt_of_lt_of_le hg groups, above ▸ ha, kappas ▸ hk⟩

/-- The groups of cube `cube` with `more` appended. -/
theorem appendGroups_length (P : Placements) {cube : Nat} (hcube : cube < 3) (more : List Group) :
    ((P.groups.set cube (P.groups[cube] ++ more))[cube]?.getD []).length =
      (P.groups[cube]?.getD []).length + more.length := by
  simp [Vector.getElem?_eq_getElem hcube]

/-- Groups appended twice are appended once. -/
theorem appendGroups_append (P : Placements) {cube : Nat} (hcube : cube < 3) (more more' : List Group) :
    ({ ({ P with groups := P.groups.set cube (P.groups[cube] ++ more) } : Placements) with
      groups := (P.groups.set cube (P.groups[cube] ++ more)).set cube
        ((P.groups.set cube (P.groups[cube] ++ more))[cube] ++ more') } : Placements) =
      { P with groups := P.groups.set cube (P.groups[cube] ++ (more ++ more')) } := by
  simp

/-- `Placements.place` keeps all but the groups of cube `cube`, appends groups that fit the cube, and gives one bounded
place that fits the cube for each block. It records for any hints where the kappa of each block has a window above
that covers `top` and each run of blocks of one kappa fits (`RunFits`). Its checks hold where the windows above and the
steps read their honest values (`KappasHonest`) and the power of each block reads `x^index`. -/
theorem place_honestly {s : Builder} (hs : Allocated s) {pre : (Word → UInt64) → Prop} {P : Placements}
    (hPb : PlacementsBound P s) {cube : Nat} (hcube : cube < 3) (blocks : List Block) (top : Nat)
    (aboves : ∀ (source : Source) (kappa : Kappa), P.kappas[source]? = some kappa →
      ∃ above, P.aboveWindow[source]? = some above ∧ top ≤ above.length)
    (runs : ∀ run ∈ blocks.splitBy (fun a b => a.kappa == b.kappa), RunFits P.kappas top run)
    (powers : ∀ b ∈ blocks, ValBound b.power s)
    (values : ∀ w, Agrees w s → pre w → KappasHonest w P ∧ ∀ b ∈ blocks, eval w b.power = gpow b.index) :
    Honestly s ((Placements.place cube blocks top).run P)
      (fun r t => PlacementsBound r.2 t ∧
        (∃ more, r.2 = { P with groups := P.groups.set cube (P.groups[cube] ++ more) } ∧
          ∀ group ∈ more, GroupShape P top group) ∧
        r.1.length = blocks.length ∧ ∀ place ∈ r.1, PlaceBound place t ∧ PlaceShape r.2 cube top place)
      (fun _ _ => True) pre := by
  unfold Placements.place
  dsimp only
  refine Honestly.stateSeq (Honestly.stateMapMWith _ _ (fun done outs Q t => PlacementsBound Q t ∧
      (∃ more, Q = { P with groups := P.groups.set cube (P.groups[cube] ++ more) } ∧
        ∀ group ∈ more, GroupShape P top group) ∧
      outs.flatten.length = done.flatten.length ∧
      ∀ places ∈ outs, ∀ place ∈ places, PlaceBound place t ∧ PlaceShape Q cube top place)
    hs ⟨hPb, ⟨[], by simp, by simp⟩, rfl, by simp⟩ ?_) fun r t ht _ ⟨hQ, hmore, hlen, hplaces⟩ => ?_
  · intro done run rest outs Q t split ht kt ⟨hQ, ⟨more, eQ, hmore⟩, hlen, hplaces⟩
    subst eQ
    have hrun : run ∈ blocks.splitBy (fun a b => a.kappa == b.kappa) := by rw [split]; simp
    have fitsRun := runs run hrun
    have inBlocks : ∀ b ∈ run, b ∈ blocks := fun b hb => by
      rw [← List.flatten_splitBy (fun a b => a.kappa == b.kappa) blocks]
      exact List.mem_flatten.mpr ⟨run, hrun, hb⟩
    have hgroups := appendGroups_length P hcube more
    refine Honestly.stateQuiet (allConstant_run (fun b : Block => b) run _ t) ?_
    split
    · rename_i hall
      have none : ∀ b ∈ run, b.power.cells = none := fun b hb => by
        simpa using List.all_eq_true.mp hall b hb
      refine (Honestly.stateMapMWith _ run (fun done' outs' Q' u =>
          Q' = { P with groups := P.groups.set cube (P.groups[cube] ++ more) } ∧ Keeps t u ∧
            outs'.length = done'.length ∧ ∀ place ∈ outs', PlaceBound place u ∧ PlaceShape Q' cube top place) ht ⟨rfl,
              .refl t, rfl, by simp⟩
        fun done' b rest' outs' Q' u split' hu ku ⟨eQ', ku', hl, hp⟩ => ?_).imp (fun _ _ h => h)
        (fun r u _ _ ⟨eQ', ku', hl, hp⟩ => ?_) fun _ _ _ _ h => h
      · subst eQ'
        have hb : b ∈ run := by rw [split']; simp
        have hpow := fitsRun.constants b hb (none b hb)
        have lt := fitsRun.fixed none b hb
        obtain ⟨kappa, hk⟩ := fitsRun.known b hb
        obtain ⟨above, ha, alen⟩ := aboves _ _ hk
        refine Honestly.liftSeq (Honestly.ofQuiet (B := fun bits _ => bits = (List.range top).map fun k =>
            Val.constant (if b.index.testBit k then 1 else 0)) hu
          (R := fun _ _ => True) (by rw [hpow]; exact exponentBits_constant 0 top lt u) rfl fun _ _ _ => trivial)
          fun bits u' hu' ku'' hbits => ?_
        subst hbits
        refine Honestly.pure hu' ⟨rfl, ku'.trans ku'', by simp [hl], fun place mem => ?_⟩ fun _ _ _ => trivial
        rcases List.mem_append.mp mem with mem | mem
        · exact ⟨(hp place mem).1.grow ku''.size, (hp place mem).2⟩
        · rw [List.mem_singleton.mp mem]
          refine ⟨fun v hv => ?_, by simp, above, ha, alen⟩
          obtain ⟨k, -, rfl⟩ := List.mem_map.mp hv
          exact constant_bound _ u'
      · obtain ⟨outs', Q'⟩ := r
        dsimp only at eQ' hl hp ⊢
        subst eQ'
        have runLen : outs'.length = run.length := hl
        refine ⟨hQ.grow ku'.size, ⟨more, rfl, hmore⟩, by simp [hlen, runLen], fun places mem place mp => ?_⟩
        rcases List.mem_append.mp mem with mem | mem
        · exact ⟨(hplaces places mem place mp).1.grow ku'.size, (hplaces places mem place mp).2⟩
        · rw [List.mem_singleton.mp mem] at mp
          exact hp place mp
    · rename_i hall
      obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem_splitBy hrun)
      have cells : ∃ b ∈ first :: rest, b.power.cells.isSome := by
        by_contra no
        refine hall (List.all_eq_true.mpr fun b hb => ?_)
        simpa using fun h => no ⟨b, hb, h⟩
      obtain ⟨kappa, hk, lowValue, valueHigh, stepOne, fits, firstFits, aligned, indices⟩ := fitsRun.group cells
      obtain ⟨above, ha, alen⟩ := aboves _ _ hk
      refine (group_honestly ht hQ hcube first rest hk ha (by omega) lowValue valueHigh stepOne fits firstFits aligned
        indices fitsRun.constants (fun b hb => valBound_grow (powers b (inBlocks b hb)) kt.size)
        fun w hw hp => ?_).imp (fun _ _ h => h) (fun r u _ ku ⟨hQ', ⟨low, high, lowLen, highLen, eQ'⟩, hplaces'⟩ => ?_)
        fun _ _ _ _ h => h
      · obtain ⟨kappasHonest, powersHonest⟩ := values w (kt.agrees hw) hp
        exact ⟨(kappasHonest _ _ _ hk ha).1, (kappasHonest _ _ _ hk ha).2,
          fun b hb => powersHonest b (inBlocks b hb)⟩
      · rw [eQ', appendGroups_append P hcube] at hQ' ⊢
        have hgroups' :=
          appendGroups_length P hcube (more ++ [⟨first.kappa, log2Ceil (rest.length + 1), #v[low, high]⟩])
        refine ⟨hQ', ⟨_, rfl, fun group mem => ?_⟩, ?_, fun places mem place mp => ?_⟩
        · rcases List.mem_append.mp mem with mem | mem
          · exact hmore group mem
          · rw [List.mem_singleton.mp mem]
            exact ⟨⟨above, ha, alen⟩, lowLen, highLen⟩
        · simp [hlen, hplaces'.length_eq]
        · rcases List.mem_append.mp mem with mem | mem
          · refine ⟨(hplaces places mem place mp).1.grow ku.size, (hplaces places mem place mp).2.mono rfl rfl ?_⟩
            rw [hgroups, hgroups']
            simp
          · rw [List.mem_singleton.mp mem] at mp
            obtain ⟨_, -, hbound, window, carry, rfl, wlen⟩ := forall₂_mem_right hplaces' mp
            refine ⟨hbound, ?_, ⟨above, ha⟩, kappa, hk, by rw [wlen]; exact fits⟩
            have old : (P.groups.set cube (P.groups[cube] ++ more))[cube].length =
                (P.groups[cube]?.getD []).length + more.length := by
              rw [← hgroups, Vector.getElem?_eq_getElem hcube]
              rfl
            rw [hgroups', old, List.length_append, List.length_singleton]
            omega
  · refine Honestly.pure ht ⟨hQ, hmore, ?_, fun place mem => ?_⟩ fun _ _ _ => trivial
    · show r.1.flatten.length = blocks.length
      rw [hlen, List.flatten_splitBy]
    · obtain ⟨places, mps, mp⟩ := List.mem_flatten.mp mem
      exact hplaces places mps place mp

end VerifierCircuit.Proof
