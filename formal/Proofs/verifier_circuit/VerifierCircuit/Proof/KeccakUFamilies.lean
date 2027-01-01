module

public import VerifierCircuit.Proof.KeccakUSwitched
public import VerifierCircuit.Proof.WalkSwitchAt
public import VerifierCircuit.Proof.WalkSwitchSumcheckForward
public import VerifierCircuit.Proof.WalkForwardOn

/-! # The switched sumcheck in the families of the Keccak reduction

The statements of the switched walk give the structures of the reduction. The extract family is `CheckedAtU`
(`switchedExtract`). The honest family (`SwitchedHonest`) is `ForwardOnU`, the twin of `ForwardOn` over the active
front words (`switchedHonest`). The records come from the recording of the switched sumcheck (`switchedRecords`). The
stock side of the switched sumcheck is the stock sumcheck over the
active rounds followed by `spread`. The point of a stock sumcheck has one coordinate for each round, so `activeOf`
undoes `spread`. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (switchedSumcheck)

private theorem activeOf_cons {α : Type} (b : Bool) (bits : List Bool) (x : α) (xs : List α) :
    activeOf (b :: bits) (x :: xs) = if b then x :: activeOf bits xs else activeOf bits xs := by
  cases b <;> simp [activeOf]

theorem activeOf_length {α : Type} (bits : List Bool) (xs : List α) (len : xs.length = bits.length) :
    (activeOf bits xs).length = bits.count true := by
  induction bits generalizing xs with
  | nil => simp [activeOf]
  | cons b bits ih =>
    cases xs with
    | nil => simp at len
    | cons x xs => rw [activeOf_cons]; cases b <;> simp [ih xs (by simpa using len)]

theorem activeOf_spread (bits : List Bool) (xs : List E) (len : xs.length = bits.count true) :
    activeOf bits (spread bits xs) = xs := by
  induction bits generalizing xs with
  | nil => simp_all [spread, activeOf]
  | cons b bits ih =>
    cases b with
    | true =>
      cases xs with
      | nil => simp at len
      | cons x xs => simp [spread, activeOf_cons, ih xs (by simpa using len)]
    | false => simp [spread, activeOf_cons, ih xs (by simpa using len)]

theorem zerosOf_spread (bits : List Bool) (xs : List E) : ZerosOf bits (spread bits xs) := by
  induction bits generalizing xs with
  | nil => intro p mem; simp [spread] at mem
  | cons b bits ih =>
    intro p mem off
    cases b with
    | true =>
      rcases List.mem_cons.mp (by simpa only [spread, List.zip_cons_cons] using mem) with rfl | mem
      · simp at off
      · exact ih _ p mem off
    | false =>
      rcases List.mem_cons.mp (by simpa only [spread, List.zip_cons_cons] using mem) with rfl | mem
      · rfl
      · exact ih _ p mem off

private theorem filter_zip {α : Type} :
    ∀ (bits : List Bool) (xs : List α), ((bits.zip xs).filter (·.1)).map (·.2) = activeOf bits xs
  | [], _ => by simp [activeOf]
  | _ :: _, [] => by simp [activeOf]
  | b :: bits, x :: xs => by rw [activeOf_cons, ← filter_zip bits xs]; cases b <;> simp

private theorem stockRounds_bits (w : Word → UInt64) :
    ∀ (rounds : List (Val × Option Val)) (bits : List Bool), rounds.map (fun r => eval w r.1) = bits.map bitValue →
      stockRounds w rounds = bits.zip (rounds.map fun r => r.2.map (eval w))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | r :: rounds, b :: bits, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have tail := stockRounds_bits w rounds bits h.2
    unfold stockRounds at tail ⊢
    rw [List.map_cons, List.map_cons, List.zip_cons_cons, tail, h.1]
    cases b <;> simp [bitValue, zero_ne_one]

private theorem bits_bool {w : Word → UInt64} {rounds : List (Val × Option Val)} {bits : List Bool}
    (h : rounds.map (fun r => eval w r.1) = bits.map bitValue) : ∀ r ∈ rounds, eval w r.1 = 0 ∨ eval w r.1 = 1 := by
  intro r hr
  obtain ⟨b, -, e⟩ := List.mem_map.mp (h ▸ List.mem_map_of_mem hr : eval w r.1 ∈ bits.map bitValue)
  cases b <;> simp [bitValue] at e <;> simp [← e]

/-- The stock program of the switched sumcheck at selectors that read the bits. -/
private theorem switchedStock_bits (w : Word → UInt64) (x : E) (count : Nat) {rounds : List (Val × Option Val)}
    {bits : List Bool} (sels : rounds.map (fun r => eval w r.1) = bits.map bitValue) :
    switchedStock x count (stockRounds w rounds) = (do
      let (pt, y) ← LeanVM.Protocol.Verifier.sumcheck x count (activeOf bits (rounds.map fun r => r.2.map (eval w)))
      pure (spread bits pt, y)) := by
  have len : bits.length ≤ (rounds.map fun r => r.2.map (eval w)).length := by
    simpa using (congrArg List.length sels).symm.le
  rw [stockRounds_bits w rounds bits sels, switchedStock_spread, filter_zip, List.map_fst_zip len]

/-- The point of a stock sumcheck has one coordinate for each round. -/
theorem sumcheck_stock_length (count : Nat) (eqs : List (Option E)) {x : E} {σ σ' : VerifierProgramState}
    {pt : List E} {y : E} (run : stockRun (LeanVM.Protocol.Verifier.sumcheck x count eqs) σ = some ((pt, y), σ')) :
    pt.length = eqs.length := by
  induction eqs generalizing x σ pt y with
  | nil => cases run; rfl
  | cons eq eqs ih =>
    simp only [LeanVM.Protocol.Verifier.sumcheck] at run
    rw [stockRun_bind] at run
    obtain ⟨⟨m, σ₁⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
    dsimp only at run
    rw [stockRun_bind] at run
    obtain ⟨⟨c, σ₂⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
    dsimp only at run
    rw [stockRun_bind] at run
    obtain ⟨⟨⟨pt', y'⟩, σ₃⟩, sub, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    exact congrArg Nat.succ (ih sub)

/-- A front run of the stock sumcheck followed by `spread` is a front run of the stock sumcheck on the active
coordinates. -/
private theorem front_unspread {w : Word → UInt64} {t u : Transcript} (bits : List Bool) {x : E} {count : Nat}
    {eqs : List (Option E)} (len : eqs.length = bits.count true) {pt : List E} {y : E}
    (h : FrontRunU w t u (do
      let (pt, y) ← LeanVM.Protocol.Verifier.sumcheck x count eqs
      pure (spread bits pt, y)) (pt, y)) :
    FrontRunU w t u (LeanVM.Protocol.Verifier.sumcheck x count eqs) (activeOf bits pt, y) ∧
      spread bits (activeOf bits pt) = pt := by
  obtain ⟨cells, units, scalars, front, us, inside, stock⟩ := h
  have back (rest : Bytes) (roots : Roots) (log : Read) :
      stockRun (LeanVM.Protocol.Verifier.sumcheck x count eqs)
          (stockState w t (frontBytes w (activeWords w units t.front.size cells) ++ rest) roots log) =
        some ((activeOf bits pt, y), stockState w u rest roots {log with scalars := log.scalars ++ scalars}) ∧
      spread bits (activeOf bits pt) = pt := by
    have run := stock rest roots log
    rw [stockRun_bind] at run
    obtain ⟨⟨⟨pt', y'⟩, σ⟩, hx, e⟩ := Option.bind_eq_some_iff.mp run
    change some ((spread bits pt', y'), σ) = some _ at e
    obtain ⟨hp, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    rw [activeOf_spread bits pt' ((sumcheck_stock_length count eqs hx).trans len)]
    exact ⟨hx, rfl⟩
  exact ⟨⟨cells, units, scalars, front, us, inside, fun rest roots log => (back rest roots log).1⟩,
    (back [] [] {}).2⟩

theorem switchedExtract : SwitchedExtract CheckedAtU where
  ofChecked h keeps := h.toU keeps
  bind hf hg := hf.bind hg
  imp h hb hpre hpost := ⟨fun run =>
    let ⟨hb', sb, hu, ha, law⟩ := h.check run
    ⟨hb', sb, hu, hb _ _ ha, fun sat => (law sat).imp_right fun go ok => (go (hpre ok)).imp_left (hpost _ ok)⟩⟩
  sumcheck {w s t} claim count rounds bits base hs ht hc bounds len := by
    have h := switchedSumcheck_at hs ht base claim hc count rounds bounds
    constructor
    intro a u b run
    obtain ⟨hb, sb, hu, ⟨hpt, hy⟩, law⟩ := h.check run
    refine ⟨hb, sb, hu, ⟨hpt, hy, switchedSumcheck_length claim count rounds run⟩, fun sat => ?_⟩
    obtain ⟨back, go⟩ := law sat
    refine ⟨back, fun sels => ?_⟩
    obtain ⟨-, front⟩ := go (bits_bool sels)
    rw [switchedStock_bits w _ count sels] at front
    obtain ⟨front, e⟩ := front_unspread bits (by rw [activeOf_length _ _ (by simp [len])]) front
    exact ⟨e ▸ zerosOf_spread bits _, front⟩

/-- The facts of the honest family of a walk with switched steps that the reduction uses. A present lemma of
`ForwardOn` carries over when the walk keeps the units. The chain passes the run of the first walk, since the switched
sumcheck starts from a sponge with nothing pending. -/
structure SwitchedHonest (Fwd : ∀ {α β : Type}, Builder → Transcript → Walk α → VerifierProgram β →
    (α → Builder → Prop) → ((Word → UInt64) → α → β → Prop) → Prop) : Prop where
  ofForwardOn : ∀ {α β : Type} {s t} {f : Walk α} {p : VerifierProgram β} {B R},
    ForwardOn s t f p B R → KeepsUnits f → Fwd s t f p B R
  bind : ∀ {α β γ δ : Type} {s t} {f : Walk α} {g : α → Walk β} {p : VerifierProgram γ}
    {k : γ → VerifierProgram δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {R : (Word → UInt64) → α → γ → Prop} {S : (Word → UInt64) → β → δ → Prop}, Fwd s t f p B R →
    (∀ a u b z, (f.run t).run s = some ((a, u), b) → s.values.size ≤ b.values.size →
      (∀ w, Agrees w b → Agrees w s) → B a b → (∀ w, Agrees w b → R w a z) → Fwd b u (g a) (k z) C S) →
    Fwd s t (f >>= g) (p >>= k) C S
  sumcheck : ∀ {s t} (claim : Val) (count : Nat) (rounds : List (Val × Option Val)) (bits : List Bool) (x : E)
    (eqs : List (Option E)), t.sponge.pending = [] → ValBound claim s →
    (∀ r ∈ rounds, ValBound r.1 s ∧ ∀ y ∈ r.2, ValBound y s) → bits.length = rounds.length →
    NamedValue s eval claim x → NamedValue s (fun w rs => rs.map fun r => r.2.map (eval w)) rounds eqs →
    NamedValue s (fun w rs => rs.map fun r => eval w r.1) rounds (bits.map bitValue) →
    Fwd s t (switchedSumcheck claim count rounds) (LeanVM.Protocol.Verifier.sumcheck x count (activeOf bits eqs))
      (fun r b => ListBound r.1 b ∧ ValBound r.2 b ∧ r.1.length = rounds.length)
      (fun w r y => (activeOf bits (r.1.map (eval w)), eval w r.2) = y ∧ ZerosOf bits (r.1.map (eval w)))

/-- `ForwardOn` over the active front words. A run that the walk records replays each accepting stock run. -/
structure ForwardOnU {α β : Type} (s : Builder) (t : Transcript) (f : Walk α) (p : VerifierProgram β)
    (B : α → Builder → Prop) (R : (Word → UInt64) → α → β → Prop) : Prop where
  replay : ∀ {a u b}, (f.run t).run s = some ((a, u), b) → ∀ {q q' y}, Synchronized s t q →
    stockRun p q = some (y, q') → ForwardPrefixU s t b u ∧ Synchronized b u q' ∧ B a b ∧ ∀ w, Agrees w b → R w a y

theorem ForwardU.onRecording {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {B : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop} (hf : ForwardU s t f p B R) :
    ForwardOnU s t f p B R := by
  constructor
  intro a u b rec q q' y sync run
  obtain ⟨v, tr, d, re, rest⟩ := hf.replay sync run
  rw [rec] at re
  cases re
  exact rest

/-- A present `ForwardOn` lemma of a walk with no switched step holds over the active front words. -/
theorem ForwardOn.toU {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {B : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop} (h : ForwardOn s t f p B R)
    (keeps : KeepsUnits f) : ForwardOnU s t f p B R := by
  constructor
  intro a u b rec q q' y sync run
  obtain ⟨pre, sync', ha, hr⟩ := h.replay rec sync run
  obtain ⟨units, reads, -⟩ := keeps.run rec
  obtain ⟨xs, hx, bx⟩ := pre.bytes
  exact ⟨⟨pre.size, pre.agrees, reads, xs, [], hx, by simp [units], by simp,
    fun w hw => (activeWords_nil w _ xs).symm ▸ bx w hw⟩, sync', ha, hr⟩

/-- A walk and its continuation replay a stock program and its continuation. The continuation also has the run of
the first walk. -/
theorem ForwardOnU.bindRun {α β γ δ : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {p : VerifierProgram γ} {k : γ → VerifierProgram δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {R : (Word → UInt64) → α → γ → Prop} {S : (Word → UInt64) → β → δ → Prop} (hf : ForwardOnU s t f p B R)
    (hg : ∀ a u b z, (f.run t).run s = some ((a, u), b) → ForwardPrefixU s t b u → B a b →
      (∀ w, Agrees w b → R w a z) → ForwardOnU b u (g a) (k z) C S) :
    ForwardOnU s t (f >>= g) (p >>= k) C S := by
  constructor
  intro v tr d rec q q' y sync run
  change ((f.run t).run s).bind _ = _ at rec
  obtain ⟨⟨⟨a, u⟩, b⟩, first, last⟩ := Option.bind_eq_some_iff.mp rec
  rw [stockRun_bind] at run
  obtain ⟨⟨z, mid⟩, left, right⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨pre, sync', ha, names⟩ := hf.replay first sync left
  obtain ⟨suf, out, hv, hy⟩ := (hg a u b z first pre ha names).replay last sync' right
  exact ⟨pre.trans suf, out, hv, hy⟩

/-- From a sponge with no pending value and selectors that read the bits, the switched sumcheck replays the stock
sumcheck over the active rounds. -/
theorem switchedSumcheck_active {s : Builder} (t : Transcript) (empty : t.sponge.pending = []) (claim : Val)
    (count : Nat) (rounds : List (Val × Option Val)) (bits : List Bool) (x : E) (eqs : List (Option E))
    (hc : ValBound claim s) (bounds : ∀ r ∈ rounds, ValBound r.1 s ∧ ∀ y ∈ r.2, ValBound y s)
    (len : bits.length = rounds.length) (ec : NamedValue s eval claim x)
    (ee : NamedValue s (fun w rs => rs.map fun r => r.2.map (eval w)) rounds eqs)
    (es : NamedValue s (fun w rs => rs.map fun r => eval w r.1) rounds (bits.map bitValue)) :
    ForwardU s t (switchedSumcheck claim count rounds) (LeanVM.Protocol.Verifier.sumcheck x count (activeOf bits eqs))
      (fun r b => ListBound r.1 b ∧ ValBound r.2 b ∧ r.1.length = rounds.length)
      (fun w r y => (activeOf bits (r.1.map (eval w)), eval w r.2) = y ∧ ZerosOf bits (r.1.map (eval w))) := by
  have sels := es (hints s) fun _ _ => rfl
  have h := switchedSumcheck_forward t empty count hc ec rounds bounds (bits_bool sels)
  have named : rounds.map (fun r => r.2.map (eval (hints s))) = eqs := ee (hints s) fun _ _ => rfl
  rw [switchedStock_bits _ x count sels, named] at h
  have eqLen : eqs.length = bits.length := by rw [← named]; simp [len]
  constructor
  intro q q' y sync run
  have run' : stockRun (do
      let (pt, y) ← LeanVM.Protocol.Verifier.sumcheck x count (activeOf bits eqs)
      pure (spread bits pt, y)) q = some ((spread bits y.1, y.2), q') := by
    rw [stockRun_bind, run]
    rfl
  obtain ⟨a, u, b, re, pre, sync', ⟨hpt, hy⟩, names⟩ := h.replay sync run'
  have ylen := (sumcheck_stock_length count _ (y := y.2) run).trans (activeOf_length bits eqs eqLen)
  refine ⟨a, u, b, re, pre, sync', ⟨hpt, hy, switchedSumcheck_length claim count rounds re⟩, fun w hw => ?_⟩
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj (names w hw)
  rw [e₁, e₂, activeOf_spread bits y.1 ylen]
  exact ⟨rfl, zerosOf_spread bits y.1⟩

theorem switchedHonest : SwitchedHonest ForwardOnU where
  ofForwardOn h keeps := h.toU keeps
  bind hf hg := hf.bindRun fun a u b z run pref hb hr => hg a u b z run pref.size pref.agrees hb hr
  sumcheck claim count rounds bits x eqs empty hc bounds len ec ee es :=
    (switchedSumcheck_active _ empty claim count rounds bits x eqs hc bounds len ec ee es).onRecording

theorem switchedRecords : SwitchedRecords where
  sumcheck claim count rounds hs ht empty hc bounds := by
    obtain ⟨⟨a, u⟩, b, run, hb, sb, hu, ⟨hpt, hy⟩, -⟩ :=
      switchedSumcheck_stage hs ht empty claim hc count rounds bounds
    exact ⟨a, u, b, run, hb, sb.size, hu, hpt, hy, switchedSumcheck_length claim count rounds run⟩

end VerifierCircuit.Proof
