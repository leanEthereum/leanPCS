module

public import VerifierCircuit.Proof.StackUGroup
import Mathlib.Data.List.SplitBy

/-! # The places of the blocks of a cube in the extract direction

`place_checked` reads `Placements.place`. The blocks split into runs of one kappa (`List.splitBy`). A run whose powers
are all constants gets the bits of each index (`exponentBits_checked`), and another run is a group (`group_checked`).
Each place reads as the stock placement of its block, also after later runs append groups (`PlaceReads.append`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Placement)

attribute [local instance] lexOrd

/-- The test whether each power of a run is a constant reads the builder only. -/
private theorem constantRun_quiet (run : List Block) (P : Placements) (s : Builder) :
    ∃ b, ((run.allM (m := StateT Placements Build) fun block => do
      let value ← liftM block.power.value
      pure (decide (block.power = Val.constant value))).run P).run s = some ((b, P), s) := by
  induction run with
  | nil => exact ⟨true, by rw [List.allM_nil]; rfl⟩
  | cons block run ih =>
    obtain ⟨b, run⟩ := ih
    rw [List.allM_cons, run_quiet_bind rfl]
    split
    · exact ⟨b, run⟩
    · exact ⟨false, rfl⟩

/-- The blocks of a chain of equal kappas have the kappa of the first. -/
private theorem chain_kappa : ∀ {first : Block} {rest : List Block},
    (first :: rest).IsChain (fun a b => (a.kappa == b.kappa) = true) → ∀ b ∈ rest, b.kappa = first.kappa
  | _, [], _ => fun _ h => nomatch h
  | _, _ :: _, chain => by
    obtain ⟨e, tail⟩ := List.isChain_cons_cons.mp chain
    have e := beq_iff_eq.mp e
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact e.symm
    · exact (chain_kappa tail b hb).trans e.symm

/-- A relation into a flattened list splits along the parts. -/
private theorem forall₂_flatten_left {α β : Type} {R : α → β → Prop} : ∀ {xss : List (List α)} {ys : List β},
    List.Forall₂ R xss.flatten ys → ∃ yss, List.Forall₂ (List.Forall₂ R) xss yss ∧ ys = yss.flatten
  | [], _, h => ⟨[], .nil, by simpa using List.forall₂_nil_left_iff.mp h⟩
  | xs :: _, ys, h => by
    rw [List.flatten_cons] at h
    have h₁ := List.forall₂_take xs.length h
    have h₂ := List.forall₂_drop xs.length h
    rw [List.take_left' rfl] at h₁
    rw [List.drop_left' rfl] at h₂
    obtain ⟨yss, hyss, e⟩ := forall₂_flatten_left h₂
    exact ⟨ys.take xs.length :: yss, .cons h₁ hyss, by rw [List.flatten_cons, ← e, List.take_append_drop]⟩

/-- A run has one bounded place for each block. The place of a run of one block is fixed, or it has an empty window and
the constant carry zero. -/
private def RunBound (t : Builder) (run : List Block) (places : List Place) : Prop :=
  places.length = run.length ∧ (∀ place ∈ places, PlaceBound place t) ∧
    ∀ b, run = [b] → ∀ place ∈ places,
      (∃ bits kappa, place = .fixed bits kappa) ∨ ∃ g, place = .grouped g b.kappa [] (.constant 0)

/-- A block whose kappa no other block has lies in a run of one block, so its place is that of a run of one. -/
private theorem unique_place : ∀ {t : Builder} {runs : List (List Block)} {placess : List (List Place)},
    (∀ run ∈ runs, ∀ x ∈ run, ∀ y ∈ run, x.kappa = y.kappa) → List.Forall₂ (RunBound t) runs placess →
    ∀ (i : Nat) (b : Block), runs.flatten[i]? = some b →
      (∀ (j : Nat) (b' : Block), runs.flatten[j]? = some b' → b'.kappa = b.kappa → j = i) →
      ∀ place : Place, placess.flatten[i]? = some place →
        (∃ bits kappa, place = .fixed bits kappa) ∨ ∃ g, place = .grouped g b.kappa [] (.constant 0)
  | _, _, _, _, .nil, _, _, hb, _, _, _ => by simp at hb
  | t, run :: runs, places :: placess, same, .cons ⟨len, _, single⟩ rest, i, b, hb, unique, place, hp => by
    rw [List.flatten_cons] at hb unique
    rw [List.flatten_cons] at hp
    by_cases inside : i < run.length
    · rw [List.getElem?_append_left inside] at hb
      rw [List.getElem?_append_left (len ▸ inside)] at hp
      have one : run.length = 1 := by
        by_contra more
        have other : (if i = 0 then 1 else 0) < run.length := by split <;> omega
        have e := unique _ run[if i = 0 then 1 else 0] (by rw [List.getElem?_append_left other,
          List.getElem?_eq_getElem other]) (same run List.mem_cons_self _ (List.getElem_mem other) b
            (List.mem_of_getElem? hb))
        split at e <;> omega
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp one
      obtain rfl : i = 0 := by omega
      obtain rfl : x = b := Option.some.inj hb
      exact single x rfl place (List.mem_of_getElem? hp)
    · rw [List.getElem?_append_right (by omega)] at hb
      rw [List.getElem?_append_right (by omega), len] at hp
      refine unique_place (fun r m => same r (List.mem_cons_of_mem _ m)) rest _ b hb (fun j b' hj e => ?_) place hp
      have := unique (run.length + j) b' (by rw [List.getElem?_append_right (by omega)]; simpa using hj) e
      omega

/-- The extract reading of `Placements.place` at each cube. -/
theorem place_checked (cube : Fin 3) : PlaceStep cube := by
  intro blocks top q Q positive small few hq hQ powers kappas
  replace small : top ≤ 32 := small
  unfold Placements.place
  dsimp only
  generalize hruns : List.splitBy _ blocks = runs
  have flat : runs.flatten = blocks := hruns ▸ List.flatten_splitBy _ blocks
  have shape : ∀ run ∈ runs, ∃ first rest, run = first :: rest ∧ ∀ b ∈ rest, b.kappa = first.kappa := by
    intro run m
    rw [← hruns] at m
    obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem_splitBy m)
    exact ⟨first, rest, rfl, chain_kappa (List.isChain_of_mem_splitBy m)⟩
  have same : ∀ run ∈ runs, ∀ x ∈ run, ∀ y ∈ run, x.kappa = y.kappa := by
    intro run m x hx y hy
    obtain ⟨first, rest, rfl, one⟩ := shape run m
    have kappa : ∀ z ∈ first :: rest, z.kappa = first.kappa := fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · rfl
      · exact one z hz
    rw [kappa x hx, kappa y hy]
  have powersRun : ∀ run ∈ runs, ∀ b ∈ run, ValBound b.power q := fun run m b mb =>
    powers b (by rw [← flat]; exact List.mem_flatten.mpr ⟨run, m, mb⟩)
  have runsFew : ∀ run ∈ runs, run.length ≤ 2 ^ 8 := fun run m =>
    (List.sublist_flatten_of_mem m).length_le.trans (flat ▸ few)
  rw [StateT.run_bind]
  refine Checked.seq (B := fun (r : List (List Place) × Placements) t => PlacementsBound r.2 t ∧
      (∃ more, r.2 = { Q with groups := Q.groups.set cube (Q.groups[cube] ++ more) }) ∧
      List.Forall₂ (RunBound t) runs r.1)
    (P := fun w (r : List (List Place) × Placements) => ∀ value, KappasRead w value Q →
      List.Forall₂ (fun run places => ∀ ps,
      List.Forall₂ (BlockReads w value) run ps → (∀ p ∈ ps, p.index < 2 ^ 32) →
        List.Forall₂ (PlaceReads w value r.2.groups[cube]) places ps) runs r.1) ?_
    fun r t ht qt ⟨hb, ⟨more, e⟩, hplaces⟩ => ?_
  · clear hruns flat powers
    induction runs generalizing q Q with
    | nil => exact Checked.pure hq ⟨hQ, ⟨[], by simp⟩, .nil⟩ fun _ _ _ _ => .nil
    | cons run runs ih =>
      obtain ⟨first, rest, rfl, one⟩ := shape _ List.mem_cons_self
      have powersOne : ∀ b ∈ first :: rest, ValBound b.power q := powersRun _ List.mem_cons_self
      rw [List.mapM_cons, StateT.run_bind]
      refine Checked.seq (B := fun (r : List Place × Placements) t => PlacementsBound r.2 t ∧
          (∃ more, r.2 = { Q with groups := Q.groups.set cube (Q.groups[cube] ++ more) }) ∧
          RunBound t (first :: rest) r.1)
        (P := fun w (r : List Place × Placements) => ∀ value, KappasRead w value Q → ∀ ps,
          List.Forall₂ (BlockReads w value) (first :: rest) ps → (∀ p ∈ ps, p.index < 2 ^ 32) →
            List.Forall₂ (PlaceReads w value r.2.groups[cube]) r.1 ps) ?_ fun r t ht qt ⟨hb, ⟨m₁, e⟩, hrun⟩ => ?_
      · obtain ⟨b, quiet⟩ := constantRun_quiet (first :: rest) Q q
        refine Checked.quietState quiet ?_
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine (group_checked hq hQ cube.isLt first rest one (runsFew _ List.mem_cons_self) positive small kappas
            powersOne).imp
            (fun r t _ _ ⟨hb, ⟨g, e⟩, len, pb, single⟩ => ⟨hb, ⟨[g], e⟩, by simpa using len, pb,
              fun x hx place hp => ?_⟩) fun w r _ h value kread ps blocksR idx => h value ps kread blocksR idx
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp hx
          rw [single rfl] at hp
          exact .inr ⟨_, List.mem_singleton.mp hp⟩
        · simp only [↓reduceIte]
          have body : ∀ block ∈ first :: rest, ∀ t, Allocated t → q.values.size ≤ t.values.size →
              Checked t ((do
                let bits ← liftM (exponentBits block.power block.index 0 top)
                pure (Place.fixed bits block.kappa) : StateT Placements Build Place).run Q)
              (fun r u => r.2 = Q ∧ PlaceBound r.1 u ∧ ∃ bits, r.1 = .fixed bits block.kappa)
              (fun w r => ∀ (groups : List Group) value p, BlockReads w value block p → p.index < 2 ^ 32 →
                PlaceReads w value groups r.1 p) := by
            intro block m t ht qt
            refine Checked.liftSeq (exponentBits_checked ht (valBound_grow (powersOne block m) qt) block.index 0 top
              (Nat.zero_le _) (by omega)) fun bits u hu tu ⟨hbits, hlen⟩ => ?_
            exact Checked.pure hu ⟨rfl, hbits, bits, rfl⟩ fun w _ read groups value p ⟨size, power⟩ idx => ⟨size, by
              obtain ⟨_, e⟩ := read p.index (by omega) power
              rw [e, hlen, selectorPoint_natBits]⟩
          refine (Checked.stateMapM _
            (fun (block : Block) place t => PlaceBound place t ∧ ∃ bits, place = .fixed bits block.kappa)
            (fun w (block : Block) place => ∀ (groups : List Group) value p, BlockReads w value block p →
              p.index < 2 ^ 32 → PlaceReads w value groups place p)
            (fun _ _ _ _ h g => ⟨h.1.grow g, h.2⟩) _ hq body).imp
            (fun r t _ qt ⟨e, h⟩ => ⟨by rw [e]; exact hQ.grow qt, ⟨[], by rw [e]; simp⟩, h.length_eq.symm,
              fun place m => by obtain ⟨_, _, hp, _⟩ := forall₂_exists_left h place m; exact hp,
              fun x _ place m => ?_⟩)
            fun w r _ h value _ ps blocksR idx => forall₂_pair (fun block place p m read blockR =>
              read _ value p blockR (idx p m)) h blocksR
          obtain ⟨_, _, _, bits, rfl⟩ := forall₂_exists_left h place m
          exact .inl ⟨bits, _, rfl⟩
      · obtain ⟨places, Q₁⟩ := r
        simp only at e
        subst e
        rw [StateT.run_bind]
        refine Checked.seq (ih ht hb kappas (fun r m => shape r (List.mem_cons_of_mem _ m))
          (fun r m => same r (List.mem_cons_of_mem _ m))
          (fun r m b mb => valBound_grow (powersRun r (List.mem_cons_of_mem _ m) b mb) qt)
          fun r m => runsFew r (List.mem_cons_of_mem _ m))
          fun r u hu tu ⟨hb', ⟨m₂, e⟩, hrest⟩ => ?_
        obtain ⟨placess, Q₂⟩ := r
        simp only at e
        subst e
        refine Checked.pure hu ⟨hb', ⟨m₁ ++ m₂, by simp⟩,
          .cons ⟨hrun.1, fun place m => (hrun.2.1 place m).grow tu, hrun.2.2⟩ hrest⟩
          fun w _ tailR headR value kread => .cons (fun ps blocksR idx => ?_) (tailR value kread)
        exact (headR value kread ps blocksR idx).imp fun place p h => by simpa using h.append m₂
  · obtain ⟨placess, R⟩ := r
    simp only at e
    subst e
    replace hplaces : List.Forall₂ (RunBound t) runs placess := hplaces
    have lengths : placess.flatten.length = blocks.length := by
      have sum : ∀ {xs : List (List Block)} {ys : List (List Place)}, List.Forall₂ (RunBound t) xs ys →
          ys.flatten.length = xs.flatten.length := by
        intro xs ys h
        induction h with
        | nil => rfl
        | cons h _ ih => simp [h.1, ih]
      rw [sum hplaces, flat]
    have bounds : ∀ place ∈ placess.flatten, PlaceBound place t := fun place m => by
      obtain ⟨places, mp, m⟩ := List.mem_flatten.mp m
      obtain ⟨run, _, h⟩ := forall₂_exists_left hplaces places mp
      exact h.2.1 place m
    refine Checked.pure ht ⟨hb, ⟨rfl, rfl, rfl, rfl⟩, rfl, ⟨⟨more, by simp⟩, fun c hc => ?_⟩, lengths, bounds,
      fun i b hb unique place hp => unique_place same hplaces i b (flat ▸ hb) (fun j b' hj e => unique j b'
        (flat ▸ hj) e) place hp⟩ fun w _ reads value ps kread blocksR idx => ?_
    · rw [Fin.getElem_fin, Fin.getElem_fin, Vector.getElem_set_ne _ _ (fun h => hc (Fin.ext h).symm)]
      rfl
    · obtain ⟨pss, hpss, rfl⟩ := forall₂_flatten_left (flat ▸ blocksR)
      exact List.rel_flatten (forall₂_pair (fun run places ps m read blockR => read ps blockR fun p mp =>
        idx p (List.mem_flatten.mpr ⟨ps, m, mp⟩)) (reads value kread) hpss)

end VerifierCircuit.Proof
