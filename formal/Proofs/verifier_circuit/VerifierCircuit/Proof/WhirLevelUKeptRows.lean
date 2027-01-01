module

public import VerifierCircuit.Proof.WhirLevelUKept

/-! # The switched Merkle opening of a level

`Whir.rows` opens the level's tree where its activity bit reads one and gives zeros where it reads zero. Its pool
after the step is the pool of the opening on both branches, and it reads no front word (`rows_kept`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- The pool selects nothing, so it reads as nothing. -/
theorem poolMux : MuxChecked Universal.Merkle.openings.Pool (fun _ _ => True) (fun _ _ => ()) :=
  ⟨fun _ _ => trivial, fun hs _ _ _ => Checked.pure hs trivial fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

theorem pairMux_pool {a b : List Val} {p q : Universal.Merkle.openings.Pool} {sel : Val} {s t : Builder}
    {x : List Val × Universal.Merkle.openings.Pool} (run : (Mux.mux (a, p) sel (b, q)).run s = some (x, t)) :
    x.2 = p := by
  simp only [Mux.mux, StateT.run_bind, StateT.run_pure] at run
  obtain ⟨⟨y, c⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  rfl

theorem PoolBoundU.grow {pool : Universal.Merkle.Pool} {s t : Builder} (h : PoolBoundU pool s)
    (st : s.values.size ≤ t.values.size) : PoolBoundU pool t :=
  ⟨fun g hg => (h.1 g hg).grow st, fun g hg => (h.2.1 g hg).grow st, h.2.2⟩

private theorem appended_bound {pool after : Universal.Merkle.Pool} {tree : Universal.Merkle.Tree}
    {rowWords : OneHot} {queries : List Val} {n : Nat} {s b : Builder} (hpool : PoolBoundU pool s)
    (sb : s.values.size ≤ b.values.size) (h : LeafClaims.Appended pool after tree rowWords queries n b) :
    PoolBoundU after b ∧ pool.openings.toList <+: after.openings.toList ∧
      after.openings.size ≤ pool.openings.size + 1 ∧
      ∃ cells, after.openings = pool.openings.push ⟨tree, rowWords, queries, cells⟩ := by
  obtain ⟨gives, hg, -, hgb⟩ := h.gives
  obtain ⟨take, htk, htb⟩ := h.takes
  obtain ⟨cells, ho, -, -⟩ := h.openings
  refine ⟨⟨fun g hm => ?_, fun g hm => ?_, by rw [h.units]; exact hpool.2.2⟩, by simp [ho], by simp [ho],
    cells, ho⟩
  · rw [hg] at hm
    rcases Array.mem_append.mp hm with hm | hm
    · exact (hpool.1 g hm).grow sb
    · exact hgb g (by simpa using hm)
  · rw [htk] at hm
    rcases Array.mem_push.mp hm with hm | rfl
    · exact (hpool.2.1 g hm).grow sb
    · exact htb

/-- `Opens` reads the values only where the opening is active. -/
theorem LeafClaims.Opens.values {w : Word → UInt64} {before after : Universal.Merkle.Pool} {values values' : List Val}
    {active : Bool} {height row leafWords : Nat} {fold : List K → E}
    (h : LeafClaims.Opens w before after values active height row leafWords fold)
    (same : active = true → values'.map (eval w) = values.map (eval w)) :
    LeafClaims.Opens w before after values' active height row leafWords fold := by
  obtain ⟨o, ho, part, adds, off, on⟩ := h
  refine ⟨o, ho, part, adds, off, fun a => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := on a
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, fun free => (same a).trans (h₉ free)⟩

/-- The switched opening of a level's tree. Each run keeps the bounds of the pool and adds at most one opening, which
is the opening of `tree` where the activity bit is not the constant zero. It reads no front word. Where the activity
bit reads zero the values read zero, and where it is not the constant zero the pool holds what the opening adds. -/
theorem rows_kept (merkle : OpenKept) {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree) (positions : List Val) (rowWords : OneHot)
    (leafWords : Nat) (fold : List Word → Build Val) (F : (Word → UInt64) → List UInt64 → E)
    (hpos : ListBound positions s) (hroot : Bounded tree.root s) (hact : ValBound tree.active s)
    (hheight : OneHotBound tree.height s) (hrow : OneHotBound rowWords s) (fits : rowWords.value ≤ leafWords)
    (hfold : ∀ ws q, Allocated q → s.values.size ≤ q.values.size → (∀ i ∈ ws, i < q.values.size) →
      Checked q (fold ws) ValBound (fun w v => eval w v = F w (ws.map w)))
    (hpool : PoolBoundU pool s) :
    Checked s ((Universal.Whir.rows Universal.Merkle.openings pool tree positions rowWords fold).run t)
      (fun r b => Ready r.2 b ∧ (r.1.1.length = positions.length ∧ ListBound r.1.1 b) ∧ PoolBoundU r.1.2 b ∧
        pool.openings.toList <+: r.1.2.openings.toList ∧ r.1.2.openings.size ≤ pool.openings.size + 1 ∧
        (tree.active = .constant 0 → r.1.2 = pool) ∧
        (tree.active ≠ .constant 0 → ∃ cells, r.1.2.openings = pool.openings.push ⟨tree, rowWords, positions, cells⟩))
      (fun w r => (eval w tree.active = 0 ∨ eval w tree.active = 1) →
        (∀ roots, BackRunU w t r.2 roots [] [] (Pure.pure ()) ()) ∧
        (eval w tree.active = 0 → r.1.1.map (eval w) = List.replicate positions.length 0) ∧
        (tree.active ≠ .constant 0 → ∀ (active : Bool) (height row : Nat),
          eval w tree.active = (if active then 1 else 0) → OneHotReads w tree.height height →
          OneHotReads w rowWords row →
          LeafClaims.Opens w pool r.1.2 r.1.1 active height row leafWords (fun l => F w (l.map K.lane)))) := by
  have opened := fun (t₀ : Transcript) => merkle.kept hs t₀ pool tree positions rowWords leafWords fold F hpos hroot
    hact hheight hrow fits hfold
  have keeps := merkle.units pool tree positions rowWords fold
  have zeros : ∀ w, (positions.map fun _ => Val.constant 0).map (eval w) = List.replicate positions.length 0 := by
    intro w; simp
  have zeroBound : ∀ x ∈ positions.map (fun _ => Val.constant 0), ValBound x s := by
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact constant_bound _ _
  unfold Universal.Whir.rows
  by_cases c1 : tree.active = .constant 1
  · rw [c1, switched_one]
    constructor
    intro ⟨⟨vals, p'⟩, u⟩ d run
    obtain ⟨hd, sd, ⟨hsponge, hfront, ⟨nodes, app⟩, hb, hl⟩, law⟩ := (opened t).check run
    simp only at hsponge hfront
    obtain ⟨pb, pre, size, cells, ho⟩ := appended_bound (pool := { pool with nodes }) hpool sd app
    refine ⟨hd, sd, ⟨by rw [Ready, hsponge]; exact ht.grow sd, ⟨hl, hb⟩, pb, pre, size,
      fun h => absurd (congrArg Val.offset h) (by simp [Val.constant]), fun _ => ⟨cells, ho⟩⟩,
      fun w base holds => (law w base holds).imp_right fun opens _ => ⟨fun roots => ?_,
        fun zero => absurd zero (by simp), fun _ => by rw [c1] at opens; exact opens⟩⟩
    refine ⟨[], [], by simp [hfront], by simp [(keeps.run run).1], by simp, fun rest log => ⟨log, ?_⟩⟩
    simp only [activeWords_nil, frontBytes, List.flatMap_nil, List.nil_append, List.append_nil, stockState, hsponge]
    rfl
  by_cases c0 : tree.active = .constant 0
  · rw [c0, switched_zero]
    exact Checked.pure hs ⟨ht, ⟨by simp, zeroBound⟩, hpool, List.prefix_refl _, by simp, fun _ => rfl,
      fun h => absurd rfl h⟩ fun w _ _ => ⟨fun roots => BackRunU.pure w t roots (), fun _ => zeros w,
        fun h => absurd rfl h⟩
  constructor
  intro ⟨⟨vals, p'⟩, u⟩ d run
  obtain ⟨y, v, c, sp, e, hr, hsp, hy, rfl⟩ := switched_run c1 c0 run
  obtain ⟨t', v', which, stepRun, sponge, front, units⟩ := readIf_cases hr
  have same : t'.front = t.front ∧ t'.units = t.units ∧ t'.sponge = t.sponge := by
    rcases which with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hc, sc, ⟨hsponge, hfront, ⟨nodes, app⟩, hyb, hyl⟩, law⟩ := (opened t').check stepRun
  simp only at hsponge hfront
  have hunits := (keeps.run stepRun).1
  have hv' : Ready v' c := by rw [Ready, hsponge, same.2.2]; exact ht.grow sc
  have hselc := valBound_grow hact sc
  obtain ⟨he, ce, hspe, lawSponge⟩ := (MuxChecked.sponge.checked hc hselc (sponge ▸ hv')
    (Ready.grow ht sc)).check hsp
  have mux := MuxChecked.prod (MuxChecked.list MuxChecked.val positions.length) poolMux
  obtain ⟨hd, ed, hyd, lawOut⟩ := (mux.checked he (valBound_grow hselc ce)
    ⟨⟨hyl, fun x hx => valBound_grow (hyb x hx) ce⟩, trivial⟩
    ⟨⟨by simp, fun x hx => valBound_grow (zeroBound x hx) (sc.trans ce)⟩, trivial⟩).check hy
  have pool' : p' = y.2 := pairMux_pool hy
  obtain ⟨pb, pre, size, cells, ho⟩ := appended_bound (pool := { pool with nodes }) hpool sc app
  refine ⟨hd, sc.trans (ce.trans ed), ⟨MuxChecked.sponge.grow hspe ed, hyd.1, pool' ▸ pb.grow (ce.trans ed),
    pool' ▸ pre, pool' ▸ size, fun h => absurd h c0, fun _ => ⟨cells, pool' ▸ ho⟩⟩, fun w base holds => ?_⟩
  obtain ⟨holdsE, outOne, outZero⟩ := lawOut w base holds
  obtain ⟨holdsC, spOne, spZero⟩ := lawSponge w base holdsE
  obtain ⟨holdsS, opens⟩ := law w base holdsC
  have readSame : eval w tree.active = 0 ∨ eval w tree.active = 1 →
      readSponge w sp = readSponge w t.sponge := by
    rintro (zero | one)
    · exact spZero zero
    · rw [spOne one, sponge, hsponge, same.2.2]
  refine ⟨holdsS, fun bool => ⟨fun roots => ?_, fun zero => ?_, fun _ active height row ha hh hr => ?_⟩⟩
  · refine ⟨[], [(t.front.size, v'.front.size, tree.active)], by simp [front, hfront, same.1],
      by simp [units, hunits, same.2.1], by simp [front, hfront, same.1], fun rest log => ⟨log, ?_⟩⟩
    simp only [activeWords, List.zipIdx_nil, List.filter_nil, List.map_nil, frontBytes, List.flatMap_nil,
      List.nil_append, List.append_nil, stockState, readSame bool]
    rfl
  · simpa using congrArg Prod.fst (outZero zero)
  · rw [pool']
    refine (opens active height row ha hh hr).values fun a => ?_
    subst a
    exact congrArg Prod.fst (outOne (by simpa using ha))

end VerifierCircuit.Proof
