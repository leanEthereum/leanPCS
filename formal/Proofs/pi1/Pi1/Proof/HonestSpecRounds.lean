module

public import Pi1.Proof.HonestSpecRoundsRows
public import Pi1.Proof.HonestSpecRoundsBus
public import Pi1.Proof.Pi1Tail

/-!
# The Spec prover's tail is the honest tail

After `t, η` the Spec prover (`Prover.sumcheck`) writes the bus rounds, `a`, the row rounds, the cover, the slot rounds
and the stacks' values. If its stacks hold the model's words, each stage writes the honest tail's rounds of the model
(`Tail.honest` of `tailOf`), and the values are the stacks' true values at the point (**`sumcheck_eq`**).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Spec.Pi1.Keccak Finset Polynomial Pi1.Rounds
open Pi1.Statement
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Pi1.Proof.FiatShamir
open Spec.Transcript (KeccakChannel)
open Pi1.Proof.Knowledge (chainLayout tailChalsOf)

section Facts

variable {s : Setup} (ports : List E) (W : ℕ → ℕ → K) (draws : List E) (S : ℕ → Array K)
  (hS : ∀ g < 3, ∀ y < 2 ^ s.layout.stacks.getD g 0, (S g).getD y 0 = W g y)

include hS in
/-- The Spec prover's `C1` is the tail's trace. -/
theorem trace_spec (hsize : (S c1).size ≤ 2 ^ s.layout.stacks.getD c1 0) :
    (fun y ↦ (S c1).getD y 0) = (tailOf s ports W draws).trace := by
  funext y
  show (S 0).getD y 0 = if y < 2 ^ s.layout.stacks.getD 0 0 then W 0 y else 0
  split_ifs with hy
  · exact hS 0 (by norm_num) y hy
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by unfold c1 at hsize; omega)]
    rfl

include hS in
/-- A read of a column in its stack has the same value at the Spec prover's stacks. -/
theorem readValue_stacks (b : Bus E) (j : ℕ) (hj : Fits s.layout b.reads[j]!.column) :
    readValue b (arrayStacks S) j = readValue b (fun g y ↦ ofK (W g y)) j :=
  sum_congr rfl fun i hi ↦ by
    rw [arrayStacks, hS _ hj.1 _ (by have := mem_range.mp hi; have := hj.2; omega)]

include hS in
/-- The Spec prover's stack `g` holds the tail's stack. -/
theorem words_isTable {V g : ℕ} (hg : g < 3) (hV : s.layout.stacks.getD g 0 ≤ V) :
    IsTable V (Array.ofFn fun i : Fin (2 ^ s.layout.stacks.getD g 0) ↦ ofK ((S g).getD i 0))
      ((tailOf s ports W draws).stack g) := by
  refine ⟨by rw [Array.size_ofFn]; exact Nat.pow_le_pow_right two_pos hV, fun i _ ↦ ?_⟩
  show _ = if i < 2 ^ s.layout.stacks.getD g 0 then ofK (W g i) else 0
  split_ifs with hi
  · rw [tableOf, getD_ofFn_lt _ _ hi, hS g hg i hi]
  · rw [tableOf, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [Array.size_ofFn]; omega)]
    rfl

include hS in
/-- A form of a bus whose reads lie in their stacks has the same value at the Spec prover's stacks. -/
theorem formValue_stacks (b : Bus E) (hb : ∀ j : ℕ, Fits s.layout b.reads[j]!.column) (form : Aff E) :
    formValue b form (arrayStacks S) = formValue b form fun g y ↦ ofK (W g y) := by
  unfold formValue
  refine congrArg (form.constant + ·) (congrArg List.sum (List.map_congr_left fun jk _ ↦ ?_))
  obtain ⟨j, k⟩ := jk
  dsimp only
  rw [readValue_stacks W S hS b j (hb j)]

include hS in
/-- **The Spec prover's pair tables** hold the bus pairs' values. -/
theorem pairs_isTable (b : Bus E) (hb : ∀ j : ℕ, Fits s.layout b.reads[j]!.column) (side : ℕ) :
    IsTable 7 (Array.ofFn fun i : Fin (2 ^ 7) ↦ match b.pairs[i.val]? with
        | some (f, g) => Prover.formValue b S (Array.ofFn fun j : Fin b.reads.size ↦ Prover.readValue b S j)
          (if side = 0 then f else g)
        | none => 0)
      (pairForm b (fun g y ↦ ofK (W g y)) side) := by
  refine ⟨by rw [Array.size_ofFn], fun i hi ↦ ?_⟩
  rw [tableOf, getD_ofFn_lt _ _ hi, pairForm]
  dsimp only
  rcases b.pairs[i]? with _ | ⟨f, g⟩
  · rfl
  · dsimp only
    rw [formValue_spec, formValue_stacks W S hS b hb]

theorem formTables_isTable (b : Bus E) (form : Aff E) (vars : ℕ → ℕ) {V g : ℕ} (hg : g < 3) (hV : vars g ≤ V) :
    IsTable V ((Prover.formTables b form vars).getD g #[]) fun x ↦
      if x < 2 ^ vars g then formWeight b form g x else 0 := by
  obtain ⟨hs, he⟩ := formTables_getD b form vars hg
  refine ⟨by rw [hs]; exact Nat.pow_le_pow_right two_pos hV, fun x _ ↦ ?_⟩
  show _ = if x < 2 ^ vars g then _ else _
  split_ifs with hx
  · exact he x hx
  · rw [tableOf, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    rfl

/-- An array of the first `2^n` values of `f` holds `f`. -/
theorem ofFn_isTable (n : ℕ) (f : ℕ → E) : IsTable n (Array.ofFn fun i : Fin (2 ^ n) ↦ f i) f :=
  ⟨by rw [Array.size_ofFn], fun _ hi ↦ by rw [tableOf, getD_ofFn_lt _ _ hi]⟩

end Facts

theorem flatten_ones : ∀ {D : FiatShamir.Done}, (∀ x ∈ D, x.2.length = 1) → (D.map Prod.snd).flatten = chalsAt 0 D
  | [], _ => rfl
  | x :: D, hw => by
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp (hw x List.mem_cons_self)
    rw [List.map_cons, List.flatten_cons, flatten_ones fun x hx ↦ hw x (List.mem_cons_of_mem _ hx), hy]
    simp [chalsAt, hy]

theorem rowValue_congr {f g : ℕ → E} {r : List E} (h : ∀ i < 2 ^ r.length, f i = g i) : rowValue f r = rowValue g r :=
  sum_congr rfl fun i hi ↦ by rw [h i (mem_range.mp hi)]

theorem honestForm_append (t : Tail) {A : List E} (h : 13 ≤ A.length) (r : List E) :
    Tail.honestForm t (A ++ r) = Tail.honestForm t A := by
  simp only [Tail.honestForm, Tail.honestA, chal_append_left (show ∀ k < 6, 2 * k < A.length by omega),
    List.getD_append _ _ _ _ (show 12 < A.length by omega)]

section Tail

variable {m : Type → Type} [Monad m] [LawfulMonad m] (fs : KeccakState → m KeccakState)

/-- **The Spec prover's tail is the honest tail.** If the Spec prover's stacks hold the model's words below their
heights and `C1` has its height, it writes the honest tail's rounds of `tailOf` and then the stacks' true values at the
point. -/
theorem sumcheck_eq {s : Setup} (hfits : SetupFits s) (hp : s.layout.packs.overflow → 3 ≤ s.layout.packs.log)
    (hc1 : s.layout.packs.rowVars + 3 ≤ s.layout.stacks.getD c1 0) (ports : List E) (W : ℕ → ℕ → K) (S : ℕ → Array K)
    (hS : ∀ g < 3, ∀ y < 2 ^ s.layout.stacks.getD g 0, (S g).getD y 0 = W g y)
    (hsize : (S c1).size ≤ 2 ^ s.layout.stacks.getD c1 0) (draws : List E) (start : FiatShamir.Done)
    (hstart : start.length = 2) (h0 : tailChalsOf start = []) (c : KeccakChannel) :
    Prover.sumcheck fs s.layout S ports draws c =
      writeRounds fs chainLayout (fun d ↦ Tail.honest (tailOf s ports W draws) (tailChalsOf d))
          (7 + s.layout.rows + s.layout.packs.tables.length + s.layout.slots) start c >>= fun x ↦
        pure (Prover.send x.2 ((List.range 3).map fun g ↦ rowValue ((tailOf s ports W draws).stack g)
          (((tailOf s ports W draws).point (tailChalsOf x.1)).take ((tailOf s ports W draws).vars g)))) := by
  set t := tailOf s ports W draws with ht
  set msg : FiatShamir.Done → List E := fun d ↦ Tail.honest t (tailChalsOf d) with hmsg
  have hv : t.Valid := tailOf_valid s ports hfits hp W draws
  have htrace := trace_spec ports W draws S hS hsize
  obtain ⟨b₀, hb₀, -, -, hfit, -⟩ := tailOf_bus s ports hfits draws
  have hpre (X : FiatShamir.Done) : tailChalsOf (start ++ X) = (X.map Prod.snd).flatten := by
    rw [tailChalsOf_append (by omega), h0, List.nil_append]
  unfold Prover.sumcheck
  extract_lets x packs d vars b reads pair point words column first
  dsimp only
  have hb : b = b₀ := by
    simp only [b, x]
    exact congrArg (fun o ↦ Option.getD o ⟨#[], #[], #[]⟩) hb₀
  have hX : IsTable 7 (pair 0) t.X := pairs_isTable W S hS b (hb ▸ hfit) 0
  have hY : IsTable 7 (pair 1) t.Y := pairs_isTable W S hS b (hb ▸ hfit) 1
  have hrow := rowAt_rowVars hp
  rw [show 7 + s.layout.rows + s.layout.packs.tables.length + s.layout.slots =
      6 + ((s.layout.packs.rowAt s.layout.packs.rowVars - s.layout.packs.rowAt 0 + s.layout.slots) + 1) by
    rw [hrow, rowAt_zero]; simp only [Layout.rows]; omega, writeRounds_add, bind_assoc]
  refine foldRounds_bind fs msg start hstart _ _ _ (fun D hD hw ↦ ?_) _ _ (fun D c hD hw ↦ ?_) c
  · show Tail.honest t (tailChalsOf (start ++ D)) = _
    rw [hpre]
    exact busMessage t hX hv hY (by
      unfold Prover.terms
      exact foldl_inv (fun a : Array E ↦ a.size = 64) (fun _ _ _ ↦ Array.size_ofFn) _ Array.size_ofFn)
      (fun k hk ↦ by rw [terms_eq _ _ _ hp _ hk, htrace]; rfl) D hD hw
  dsimp only
  have hP : ((D.map Prod.snd).flatten).length = 12 := by
    rw [length_flatten_const _ (snd_length hw), List.length_map, hD]
  have hrb : Tail.chal (D.map Prod.snd).flatten (2 * ·) 6 = chalsAt 0 D := by
    simpa [hD] using chal_pairs D hw (j := 0) (by norm_num)
  have hlam : Tail.chal (D.map Prod.snd).flatten (2 * · + 1) 6 = chalsAt 1 D := by
    simpa [hD] using chal_pairs D hw (j := 1) (by norm_num)
  refine plainRound_bind fs msg (start ++ D) (by simp; omega) _ _ ?_ _ _ (fun ρ c ↦ ?_) c
  · show Tail.honest t (tailChalsOf (start ++ D)) = _
    rw [hpre]
    exact aMessage t hX hv D hD hw
  dsimp only
  set A := (D.map Prod.snd).flatten ++ [ρ] with hAdef
  have hA : A.length = 13 := by rw [List.length_append, hP]; rfl
  have hchal (j : ℕ) (hj : j < 2) : Tail.chal A (2 * · + j) 6 = chalsAt j D := by
    rw [hAdef, chal_append_left fun k hk ↦ by rw [hP]; omega]
    simpa [hD] using chal_pairs D hw hj
  have hρ : A.getD 12 0 = ρ := by
    rw [hAdef, List.getD_append_right _ _ _ _ (by omega), hP]
    rfl
  have hform : Tail.honestForm t A = t.form (chalsAt 0 D)
      [((chalsAt 0 D).foldl Prover.fold (pair 0)).getD 0 0, ((chalsAt 0 D).foldl Prover.fold (pair 0)).getD 1 0] ρ := by
    have hj (j : ℕ) (hj : j < 2) :
        Tail.pairValue t.X (chalsAt 0 D) j = ((chalsAt 0 D).foldl Prover.fold (pair 0)).getD j 0 :=
      (pairValue_foldl t hX _ (by rw [chalsAt_length, hD]) hj).symm
    have h0 := hchal 0 (by norm_num)
    simp only [add_zero] at h0
    rw [Tail.honestForm, Tail.honestA, h0, hρ, hj 0 (by norm_num), hj 1 (by norm_num)]
  set X := (Prover.runPure (b.combine (chalsAt 0 D) [((chalsAt 0 D).foldl Prover.fold (pair 0)).getD 0 0,
    ((chalsAt 0 D).foldl Prover.fold (pair 0)).getD 1 0] ρ s.layout.bytecode point)).getD (default, b) with hXdef
  have htform : Tail.honestForm t A = (X.1.constant, formWeight X.2 X.1) := hform.trans rfl
  have hlams (B : List E) : Tail.chal (A ++ B) (2 * · + 1) 6 = chalsAt 1 D := by
    rw [chal_append_left fun k hk ↦ by rw [hA]; omega, hchal 1 (by norm_num)]
  set R := Tail.joint t A (msgs A (Tail.honest t)) with hRdef
  set t0 := Tail.startTarget t A (msgs A (Tail.honest t)) with ht0
  have hR : R.Fits := Tail.joint_fits t A _ hv
  have htp : t.packs = s.layout.packs := rfl
  have hRV : R.vars = s.layout.packs.rowVars + s.layout.slots := rfl
  have hA12 : msgs A (Tail.honest t) 12 = Tail.honestA t A := by
    rw [msgs, honest_a t hv (by rw [List.length_take, hA]; rfl)]
    simp only [Tail.honestA, Tail.chal_take (show ∀ k < 6, 2 * k < 12 by omega)]
  have hRe : R.extra = Tail.linSum t (X.1.constant, formWeight X.2 X.1) := by
    rw [← htform]
    show Tail.linSum t (Tail.formAt t A (msgs A (Tail.honest t))) = _
    rw [Tail.formAt, hA12]
    rfl
  have hRl : R.lams = chalsAt 1 D := hchal 1 (by norm_num)
  have hfl : (factors (chalsAt 1 D)).length ≤ 64 := by rw [factors_length, chalsAt_length, hD]; norm_num
  set FW : ℕ → Array E := fun g ↦ (Prover.formTables X.2 X.1 vars).getD g #[] with hFW
  set chi : Keccak.Table → Prover.Joint := fun tb ↦
    ⟨(List.range 5).map (fun k ↦ (((Prover.linearTables packs (x 3) (Prover.Weights.new (x 4)) tb).getD k #[]).map
        ((factors (chalsAt 1 D)).getD 0 0 * ·), column tb k)),
      (List.range 5).map fun k ↦ ((Prover.productTables packs (x 3) (Prover.Weights.new (x 4)) tb
        (factors (chalsAt 1 D))).getD k #[], column tb ((k + 1) % 5), column tb ((k + 2) % 5))⟩ with hchi
  set raw := (Prover.rawTable packs (x 3) (Prover.Weights.new (x 4)) (factors (chalsAt 1 D)) first,
    Array.ofFn fun i : Fin (2 ^ first) ↦ ofK ((S c1).getD (packs.bWords + i) 0)) with hraw
  have hcol (tb : Keccak.Table) (σ : ℕ) : IsTable tb.rowVars (column tb σ) (slotWord tb R.trace σ) := by
    have h := ofFn_isTable tb.rowVars fun i ↦ ofK ((S c1).getD (tb.start + σ * 2 ^ tb.rowVars + i) 0)
    rwa [show (fun i ↦ ofK ((S c1).getD (tb.start + σ * 2 ^ tb.rowVars + i) 0)) = slotWord tb R.trace σ from
      funext fun i ↦ by rw [slotWord]; exact congrArg ofK (congrFun htrace _)] at h
  have H : Holds R FW words chi raw (vars c1) := by
    refine ⟨hR, by rw [hRe]; rfl, fun _ ↦ by rw [hRe]; rfl, fun g hg ↦ ?_, fun g hg ↦ ?_, ?_,
      (formTables_getD X.2 X.1 vars (show c1 < 3 by decide)).1, hc1, hv.vars 0 (by norm_num), ?_, ?_,
      fun tb htb ↦ ⟨_, _, _, rfl, fun k hk ↦ ?_, fun k hk ↦ ?_, fun σ _ ↦ hcol tb σ⟩⟩
    · rw [hRe]
      exact formTables_isTable X.2 X.1 vars hg (hv.vars g hg)
    · rw [hRe]
      exact words_isTable ports W draws S hS hg (hv.vars g hg)
    · rw [hRe]
      funext j
      simp only [Tail.linSum, Tail.stack, JointSum.word, R, Tail.joint, Tail.trace, c1]
      split_ifs <;> simp
    · simp only [JointSum.f, hRl]
      exact isTable_raw packs (x 3) (x 4) _ hfl _
    · have h := ofFn_isTable first fun i ↦ ofK ((S c1).getD (packs.bWords + i) 0)
      rwa [show (fun i ↦ ofK ((S c1).getD (packs.bWords + i) 0)) = rawWord R.packs R.trace from
        funext fun i ↦ by rw [rawWord]; exact congrArg ofK (congrFun htrace _)] at h
    · simp only [JointSum.f, hRl]
      exact isTable_linear packs (x 3) (x 4) htb hp _ hk
    · simp only [JointSum.f, hRl]
      exact isTable_product packs (x 3) (x 4) htb hp _ hk
  have hpre₁ (D' : FiatShamir.Done) (hw' : ∀ x ∈ D', x.2.length = 1) :
      tailChalsOf (start ++ D ++ [((none, msg (start ++ D)), [ρ])] ++ D') = A ++ chalsAt 0 D' := by
    rw [List.append_assoc, List.append_assoc, hpre]
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, flatten_ones hw', hAdef,
      List.append_assoc, List.singleton_append]
  have hsent {P : List E} (hP : 13 ≤ P.length) (z : List E) (c : ℕ) (hc : 5 + c ≤ P.length) :
      msgs (P ++ z) (Tail.honest t) (5 + c) = msgs P (Tail.honest t) (5 + c) := by
    simp only [msgs, List.take_append_of_le_length hc]
  have hmono : Monotone s.layout.packs.rowAt := fun a b hab ↦ by have := rowAt_le hp hab; omega
  have hd₁ : (start ++ D ++ [((none, msg (start ++ D)), [ρ])]).length = 9 := by simp [hstart, hD]
  rw [writeRounds_add, bind_assoc]
  refine foldlM_bind_writeRounds_inv fs chainLayout msg _ s.layout.packs.rowAt hmono (fun st ↦ st.2.2.2)
    (fun i D' (st : Prover.Joint × List Prover.Joint × List E × KeccakChannel) ↦ (∀ y ∈ D', y.2.length = 1) ∧ 8 +
      D'.length = s.layout.packs.rowAt i ∧
      RowsState R FW words chi raw (vars c1) (A.drop 5 ++ chalsAt 0 D')
        (fun c ↦ msgs (A ++ chalsAt 0 D') (Tail.honest t) (5 + c)) t0 i st.1 st.2.1 st.2.2.1)
    _ _ _ s.layout.packs.rowVars ?_ ?_ _ List.length_range _ ?_
  · intro i hi D' st a K'' G ⟨hw', hlen', hS'⟩ hG
    obtain ⟨J, chis, r, c'⟩ := st
    dsimp only at hS' ⊢
    have hx' : (A.drop 5 ++ chalsAt 0 D').length = s.layout.packs.rowAt i := by
      simp only [List.length_append, List.length_drop, hA, chalsAt_length]
      omega
    have hrl : r.length = i := by rw [hS'.point, rowPoint_length]
    have hA' : (A ++ chalsAt 0 D').length = 5 + s.layout.packs.rowAt i := by
      simp only [List.length_append, hA, chalsAt_length]
      omega
    rw [show s.layout.packs.rowAt (i + 1) - s.layout.packs.rowAt i =
      (if (d.find? (·.rowVars == i + 1)).isSome then 1 else 0) + 1 by rw [rowAt_succ hp i]; split_ifs <;> omega]
    rw [bind_assoc]
    refine plainRound_bind fs msg (start ++ D ++ [((none, msg (start ++ D)), [ρ])] ++ D')
      (by rw [List.length_append, hd₁]; omega) _ _ ?_ _ _ (fun y c'' ↦ ?_) c'
    · show Tail.honest t (tailChalsOf _) = _
      rw [hpre₁ D' hw', honest_rows t hv hA (by rw [chalsAt_length, htp]; have := rowAt_lt hp hi; omega),
        JointSum.honestRow,
        show (A.drop 5 ++ chalsAt 0 D').length = R.packs.rowAt i from hx', find?_rowAt hR.packs hi]
      dsimp only
      rw [← hS'.point, RowsState.message H hS' hi d rfl _ ?_ _ ?_]
      · simp only [honestSent, show (3 : ℕ) ≠ 2 by norm_num, ↓reduceIte]
        rfl
      · intro _ _ _
        rfl
      · intro _ _
        rfl
    obtain ⟨hpt, hch, -⟩ := hS'.bind hR (by have := H.low; omega) H.high hi hx' y d rfl
      (fun p ↦ if (r ++ [y]).length ≤ p.1.rowVars then p.2.bind y else p.2) fun _ _ ↦ rfl
    have hry : (r ++ [y]).length = i + 1 := by rw [hpt, rowPoint_length]
    have hw₁ : ∀ z ∈ D' ++ [((none, msg (start ++ D ++ [((none, msg (start ++ D)), [ρ])] ++ D')), [y])],
        z.2.length = 1 := fun z hz ↦ by
      rcases List.mem_append.mp hz with hz | hz
      · exact hw' z hz
      · rw [List.mem_singleton.mp hz]; rfl
    have hsent₁ (z : List E) : ∀ c < s.layout.packs.rowAt i,
        msgs (A ++ (chalsAt 0 D' ++ z)) (Tail.honest t) (5 + c) = msgs (A ++ chalsAt 0 D') (Tail.honest t) (5 + c) :=
      fun c hc ↦ by rw [← List.append_assoc]; exact hsent (by omega) z c (by omega)
    dsimp only
    rw [hch, show R.packs.tables = d from rfl, find?_zip_map _ (r ++ [y]).length _ (fun _ _ ↦ rfl) d, hry]
    cases hf : d.find? (·.rowVars == i + 1) with
    | none =>
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [pure_bind]
      simp only [writeRounds, pure_bind]
      refine (hG [((none, msg (start ++ D ++ [((none, msg (start ++ D)), [ρ])] ++ D')), [y])] _
        ⟨hw₁, ?_, ?_⟩).trans (by simp only [List.append_assoc])
      · simp only [List.length_append, List.length_singleton, rowAt_succ hp i,
          show (s.layout.packs.tables.find? (·.rowVars == i + 1)) = none from hf]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        omega
      · rw [chalsAt_append, ← List.append_assoc]
        exact hS'.next H hi hx' hf (hsent₁ [y]) y
    | some tb =>
      have htb := List.mem_of_find?_eq_some hf
      have htr : tb.rowVars = i + 1 := by simpa using List.find?_some hf
      simp only [Option.map_some, Option.isSome_some, ↓reduceIte]
      have hsucc : s.layout.packs.rowAt (i + 1) = s.layout.packs.rowAt i + 2 := by
        rw [rowAt_succ hp i, show s.layout.packs.tables.find? (·.rowVars == i + 1) = some tb from hf]
        rfl
      have hle := rowAt_le hp (show i + 1 ≤ s.layout.packs.rowVars by omega)
      have hev : Tail.honest t (A ++ (chalsAt 0 D' ++ [y])) =
          [0, 2, 4].map fun σ ↦ foldAll R.word (r ++ [y]) (tb.start >>> (i + 1) + σ) := by
        rw [honest_rows t hv hA (by
            rw [htp]; simp only [List.length_append, chalsAt_length, List.length_singleton]; omega),
          JointSum.honestRow, ← List.append_assoc,
          show (A.drop 5 ++ chalsAt 0 D' ++ [y]).length = R.packs.rowAt i + 1 by
            rw [List.length_append, hx']; rfl,
          find?_rowAt_cover hR.packs (by rw [show R.packs.tables = d from rfl, hf]; rfl),
          show (List.range R.packs.rowVars).find? (R.packs.rowAt · + 1 = R.packs.rowAt i + 1) = some i by
            simpa using find?_rowAt hR.packs hi]
        dsimp only
        rw [JointSum.evenAt, show R.packs.tables.find? (·.rowVars == i + 1) = some tb from hf]
        dsimp only
        rw [← hpt]
      have hK (k : ℕ) (hk : k < 5) : ((((r ++ [y]).take tb.rowVars).foldl Prover.Joint.bind (chi tb)).pairs.getD
          k default).2.getD 0 0 = foldAll R.word (r ++ [y]) (tb.start >>> (i + 1) + k) := by
        rw [List.take_of_length_le (by omega), H.value htb (by omega) hk, hry]
      have hK' (k : ℕ) (hk : k < 5) : (List.map (fun k ↦ ((((r ++ [y]).take tb.rowVars).foldl Prover.Joint.bind
          (chi tb)).pairs.getD k default).2.getD 0 0) (List.range 5)).getD k 0 =
          foldAll R.word (r ++ [y]) (tb.start >>> (i + 1) + k) := by
        rw [← hK k hk]
        simp [List.getD_eq_getElem?_getD, hk]
      rw [bind_assoc]
      refine plainRound_bind fs msg (start ++ D ++ [((none, msg (start ++ D)), [ρ])] ++ D' ++
          [((none, msg (start ++ D ++ [((none, msg (start ++ D)), [ρ])] ++ D')), [y])])
        (by simp only [List.length_append, hd₁, List.length_singleton]; omega) 0 _ ?_ _ _ (fun ξ c''' ↦ ?_) c''
      · show Tail.honest t (tailChalsOf _) = _
        rw [List.append_assoc _ D', hpre₁ _ hw₁, chalsAt_append]
        simp only [List.getD_cons_zero]
        rw [hev, hK' 0 (by norm_num), hK' 2 (by norm_num), hK' 4 (by norm_num)]
        rfl
      simp only [pure_bind, writeRounds]
      refine (hG [((none, msg (start ++ D ++ [((none, msg (start ++ D)), [ρ])] ++ D')), [y]),
          ((none, msg (start ++ D ++ [((none, msg (start ++ D)), [ρ])] ++ D' ++
            [((none, msg (start ++ D ++ [((none, msg (start ++ D)), [ρ])] ++ D')), [y])])), [ξ])] _
          ⟨fun z hz ↦ ?_, ?_, ?_⟩).trans (by simp only [List.append_assoc, List.singleton_append])
      · rcases List.mem_append.mp hz with hz | hz
        · exact hw' z hz
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> rfl
      · simp only [List.length_append, List.length_cons, List.length_nil, rowAt_succ hp i,
          show (s.layout.packs.tables.find? (·.rowVars == i + 1)) = some tb from hf, Option.isSome_some, ↓reduceIte]
        omega
      · rw [show chalsAt 0 (D' ++ _) = chalsAt 0 D' ++ [y, ξ] by simp [chalsAt], ← List.append_assoc]
        set g5 := List.map (fun k ↦ ((((r ++ [y]).take tb.rowVars).foldl Prover.Joint.bind (chi tb)).pairs.getD
          k default).2.getD 0 0) (List.range 5) with hg5
        set ev : List E := [g5.getD 0 0, g5.getD 2 0, g5.getD 4 0] with hevdef
        refine hS'.coverNext H hi hx' hf (hsent₁ [y, ξ]) y ξ _ rfl ev ?_ _ hRl
          (fun w σ ↦ w.modify (tb.start >>> (i + 1) + σ) (· + (cover
            (terminal tb (x 3) (x 4) (factors (chalsAt 1 D)) (r ++ [y])).linear
            (terminal tb (x 3) (x 4) (factors (chalsAt 1 D)) (r ++ [y])).product ev ξ).1 σ)) (fun _ _ ↦ rfl) _
          fun _ _ _ ↦ rfl
        show msgs (A ++ (chalsAt 0 D' ++ [y, ξ])) (Tail.honest t) (5 + (s.layout.packs.rowAt i + 1)) = ev
        rw [← List.append_assoc]
        rw [msgs, show 5 + (s.layout.packs.rowAt i + 1) = (A ++ chalsAt 0 D' ++ [y]).length by
            rw [List.length_append, hA', List.length_singleton]; omega,
          show A ++ chalsAt 0 D' ++ [y, ξ] = (A ++ chalsAt 0 D' ++ [y]) ++ [ξ] by simp, List.take_left,
          List.append_assoc, hev, hevdef, hg5, hK' 0 (by norm_num), hK' 2 (by norm_num), hK' 4 (by norm_num)]
        rfl
  · intro D' st ⟨hw', hlen', hS'⟩
    obtain ⟨J, chis, r, c'⟩ := st
    dsimp only at hS' ⊢
    have hrl : r.length = s.layout.packs.rowVars := by rw [hS'.point, rowPoint_length]
    have hxl : 8 + (chalsAt 0 D').length = s.layout.packs.rowAt s.layout.packs.rowVars := by rw [chalsAt_length]; omega
    obtain ⟨arr, hJ, hT⟩ := hS'.isTable H le_rfl
    have hpre₂ (D₃ : FiatShamir.Done) (hw₃ : ∀ x ∈ D₃, x.2.length = 1) :
        tailChalsOf (start ++ D ++ [((none, msg (start ++ D)), [ρ])] ++ D' ++ D₃) =
          A ++ chalsAt 0 D' ++ chalsAt 0 D₃ := by
      rw [List.append_assoc _ D', hpre₁ _ (fun z hz ↦ by
        rcases List.mem_append.mp hz with hz | hz
        · exact hw' z hz
        · exact hw₃ z hz), chalsAt, List.map_append, ← List.append_assoc]
      rfl
    have hend : (Tail.rowsEnd t (A ++ chalsAt 0 D') (msgs (A ++ chalsAt 0 D') (Tail.honest t))).2 =
        (R.rowState (A.drop 5 ++ chalsAt 0 D') (fun c ↦ msgs (A ++ chalsAt 0 D') (Tail.honest t) (5 + c)) t0
          s.layout.packs.rowVars).2 := by
      rw [Tail.rowsEnd, eq_append (fun ch ↦ Tail.joint t ch (msgs ch (Tail.honest t)))
          (fun ch y h ↦ Tail.joint_append t _ h) _ A (by omega),
        eq_append (fun ch ↦ Tail.startTarget t ch (msgs ch (Tail.honest t)))
          (fun ch y h ↦ Tail.startTarget_append t _ h) _ A (by omega), List.drop_append_of_le_length (by omega)]
      rfl
    refine slotRounds_bind fs msg _ (by simp; omega) _ J (fun D₃ hD₃ hw₃ ↦ ?_) _ _ (fun D₃ c hD₃ hw₃ ↦ ?_) c'
    · show Tail.honest t (tailChalsOf _) = _
      rw [hpre₂ D₃ hw₃, honest_slots t hv hA hxl, JointSum.honestSlot, hend,
        show rowPoint t.packs (A.drop 5 ++ chalsAt 0 D') t.packs.rowVars = r from hS'.point.symm, hJ, foldl_bind]
      have hcut : ¬s.layout.packs.rowVars < cut s.layout.packs := by
        obtain ⟨tb, htb, -⟩ := exists_cut hp
        have := mem_tables hp htb
        omega
      have hq : (r ++ chalsAt 0 D₃).length < R.vars := by
        rw [List.length_append, hrl, chalsAt_length, hRV]
        omega
      simp only [show ¬s.layout.packs.rowVars < cut R.packs from hcut, ↓reduceIte, List.map_nil]
      have hm := stacksMessage H.n H.coef (q := r ++ chalsAt 0 D₃) (by rw [hR.extra]; exact hq)
        (a := fun g ↦ (chalsAt 0 D₃).foldl Prover.fold (if g = c1 then arr else r.foldl Prover.fold (FW g)))
        (b := fun g ↦ (r ++ chalsAt 0 D₃).foldl Prover.fold (words g))
        (Wf := foldAll (fun j ↦ (R.rowState (A.drop 5 ++ chalsAt 0 D')
          (fun c ↦ msgs (A ++ chalsAt 0 D') (Tail.honest t)
            (5 + c)) t0 s.layout.packs.rowVars).2.getD j 0) (chalsAt 0 D₃))
        (fun g hg ↦ ?_) (fun g hg ↦ (H.words g hg).foldl _ (by rw [hR.extra]; omega)) (extra := [])
        (qe := []) List.Forall₂.nil
      · simp only [List.append_nil, List.foldl_append] at hm
        simp only [List.append_nil, List.map_map, Function.comp_def]
        rw [hm, slots_H, show R.extra.B 0 = R.word from H.word, hR.extra]
        simp only [honestSent, ↓reduceIte, List.length_append, Nat.sub_sub, List.sum_nil, add_zero]
        rfl
      · have h := (hT g hg).foldl (chalsAt 0 D₃) (V := R.vars - r.length - (chalsAt 0 D₃).length) (by
          rw [List.length_append] at hq; omega)
        rw [foldAll_add] at h
        rw [hR.extra, List.length_append, ← Nat.sub_sub]
        by_cases g0 : g = 0
        · subst g0
          simpa [foldAll, List.foldl_append] using h
        · simpa [g0, foldAll, List.foldl_append, foldl_foldT_zero] using h
    · have hs : t.slots = (chalsAt 0 D₃).length := by rw [chalsAt_length]; exact hD₃.symm
      have hslot : t.slotAt = ((A ++ chalsAt 0 D').length + ·) := funext fun j ↦ by
        show 13 + s.layout.packs.rowVars + s.layout.packs.tables.length + j = _
        simp only [List.length_append, hA, chalsAt_length]
        omega
      have hrp : rowPoint t.packs ((A ++ chalsAt 0 D' ++ chalsAt 0 D₃).drop 5) t.packs.rowVars = r := by
        rw [hS'.point, List.drop_append_of_le_length (l₁ := A ++ chalsAt 0 D')
          (by simp only [List.length_append, hA]; omega), List.drop_append_of_le_length (l₁ := A) (by omega)]
        refine List.map_congr_left fun k hk ↦ List.getD_append _ _ _ _ ?_
        have := rowAt_lt hp (List.mem_range.mp hk)
        rw [htp] at this ⊢
        simp only [List.length_append, List.length_drop, hA, chalsAt_length] at this hxl ⊢
        omega
      dsimp only
      rw [hpre₂ D₃ hw₃, Tail.point_eq, hrp, hslot, hs, chal_append_self]
      refine congrArg (fun v ↦ pure (Prover.send c v)) (List.map_congr_left fun g hg ↦ ?_)
      have hg' := List.mem_range.mp hg
      rw [wordsAt_eq]
      refine rowValue_congr fun i hi ↦ ?_
      have hi' : i < 2 ^ s.layout.stacks.getD g 0 :=
        lt_of_lt_of_le hi (Nat.pow_le_pow_right two_pos (List.length_take_le _ _))
      show ofK ((S g).getD i 0) = if i < 2 ^ s.layout.stacks.getD g 0 then ofK (W g i) else 0
      rw [ite_eq_left hi', hS g hg' i hi']
  · refine ⟨by simp, by simp [rowAt_zero], rfl, ?_, FW c1, ?_, H.size, fun j _ ↦ by simp [JointSum.rowState]⟩
    · rw [map_zip_map]
      rfl
    · have h3 : (List.range 3).map (fun g ↦ (if g = c1 then FW c1 else FW g, words g)) =
          (List.range 3).map fun g ↦ ((Prover.formTables X.2 X.1 vars).getD g #[], words g) :=
        List.map_congr_left fun g _ ↦ by split_ifs with h <;> (try subst h) <;> rfl
      have hc : 0 < cut s.layout.packs := by have := (bWords_fits hp).2.2; omega
      simp only [List.foldl_nil, show 0 < cut R.packs from hc, ↓reduceIte, h3]

end Tail

end Pi1.Proof.Honest

end
