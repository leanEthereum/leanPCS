-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Transcribed from `crates/pcs_claim/src/mask.rs` (`data_index`, `embed`, `embed_point`) and
-- `crates/membership/quotient/src/v5z/layout.rs` (`masked_witness`, `kernel_bits`, `kernel_index`, `LIMB_SLOT`,
-- `data_columns`, `put_b1`, `kernel_masks`, `MASK_GROUPS`, `mask_run`: the prover writes `T` in place);
-- `docs/ZK_PLAIN_WHIR.md` §2, §9.
import PcsQuotient5.Coins
import PcsQuotient.Opening

/-!
# v5z's committed layouts, executable

**`W`, the `h, a` layout** (`MaskHA`, `ZK_PLAIN_WHIR.md` §2; `V5zCore.haLayout`). Data of `2^(n−2)` words in a table
of `2^n`: with `d = n − 6` in-lane bits, data word `j` sits at `j`'s low `d − 1` bits, then `h = 1` (bit `d − 1`),
`a = 0` (bit `d`, lane bit `0`), then `j`'s high bits (`dataIndex`); every other word is a mask
(`RunCoins.maskW`). At `embedPoint p` (`1` at coordinate `d − 1`, `0` at `d`) the table reads the data at `p`.

**`T`, the kernel layout with partner lanes** (`MaskKer`, §9; `V5zCore.kerLayout`). For `2^m` cells, `2^(m+4)`
words, `xb = m − 4` in-lane coefficient bits: word `x + 2^xb (f₀ + 2 f₁) + 2^(xb+2) (a + 2g)` (`kernelIndex`), the
group `g = c_hi + 8 digit + 16 kind`. Data at `a = 0` only: limb slot `f = (0,0), (1,0), (0,1)` holds limb `0, 2, 1`
of the `E`-coefficient (`f₀` read with weight `Y²`, `f₁` with `Y`), slot `(1,1)` (weight `Y³`) none. The masks
(`MaskKer.masked`: every position of the groups `0 … 3`, the positions below `MASK_RUN` elsewhere, `V5zCore.kerSupport`
at `m = 24`): `μ κ`, `κ = (1, 0, 1, 1)`, on the `a = 0` slots (`RunCoins.muT`), four words on the `a = 1` slots
(`RunCoins.freeT`).
-/

namespace PcsQuotient5

open LeanVM.Parameters PcsQuotient

/-! ### `W`: the `h, a` layout -/

namespace MaskHA

/-- The in-lane bits of a table of `2^n` words, `d = n − 6` (`in_lane`, `mask.rs`). -/
def inLane (n : ℕ) : ℕ := n - laneFold

/-- **`data_index`** (`mask.rs`): where data word `j` sits in the masked table of `2^n` words. -/
def dataIndex (n j : ℕ) : ℕ :=
  let d := inLane n
  j % 2 ^ (d - 1) + 2 ^ (d - 1) + (j / 2 ^ (d - 1)) * 2 ^ (d + 1)

/-- Whether position `i` of the masked table of `2^n` words holds data: bit `d − 1` set, bit `d` clear. -/
def isData (n i : ℕ) : Bool := i / 2 ^ (inLane n - 1) % 2 == 1 && i / 2 ^ inLane n % 2 == 0

/-- The data word at a data position (`dataIndex`'s inverse). -/
def dataOf (n i : ℕ) : ℕ :=
  let d := inLane n
  i % 2 ^ (d - 1) + (i / 2 ^ (d + 1)) * 2 ^ (d - 1)

/-- **`embed`, `masked_witness`**: the data (`2^(n−2)` words) in the masked table of `2^n` words, every other word
`maskW` at its position. -/
def embed (data : Array K) (maskW : ℕ → K) : Array K :=
  let n := Nat.log2 data.size + 2
  Array.ofFn (n := 4 * data.size) fun i ↦
    if isData n i.val then data.getD (dataOf n i.val) 0 else maskW i.val

/-- **`embed_point`** (`mask.rs`, `verifier.rs`): the point of the masked table (`n` coordinates) at which it takes
the data's value at `p` (`n − 2` coordinates): `1` inserted at coordinate `d − 1` (`h`), `0` at `d` (`a`). -/
def embedPoint (p : List E) : List E :=
  let d := inLane (p.length + 2)
  p.take (d - 1) ++ [1, 0] ++ p.drop (d - 1)

end MaskHA

/-! ### `T`: the kernel layout with partner lanes -/

namespace MaskKer

/-- **`MASK_GROUPS`** (`layout.rs`): the groups whose masks are dense. -/
def maskGroups : ℕ := 4

/-- **`MASK_RUN`** (`layout.rs`'s `mask_run` at the deployed size): the in-lane positions of the sparse masks,
`2^11`. -/
def maskRun : ℕ := 2 ^ 11

/-- **`kernel_bits`** (`layout.rs`): the in-lane coefficient bits `x'' = m − 4`. -/
def kernelBits (m : ℕ) : ℕ := m - 4

/-- **`kernel_index`** (`layout.rs`): the word of limb slot `f` (`f₀ + 2 f₁`), partner bit `a`, group `g`, in-lane
position `x`. -/
def kernelIndex (m f a g x : ℕ) : ℕ := x + f * 2 ^ kernelBits m + (a + 2 * g) * 2 ^ (kernelBits m + 2)

/-- **`LIMB_SLOT`** (`layout.rs`): the slot holding limb `l`, limbs `0, 1, 2` at `f = 0, 2, 1`. -/
def limbSlot (l : ℕ) : ℕ := if l = 0 then 0 else if l = 1 then 2 else 1

/-- The limb a data slot `f < 3` holds (`limbSlot`'s inverse). -/
def slotLimb (f : ℕ) : ℕ := if f = 0 then 0 else if f = 2 then 1 else 2

/-- Whether group `g`'s in-lane position `x` is masked (`kernel_masks`'s `masked`): every position of the groups below
`maskGroups`, the positions below `min(MASK_RUN, 2^xb)` elsewhere. -/
def masked (m g x : ℕ) : Bool := g < maskGroups || x < min maskRun (2 ^ kernelBits m)

/-- **`TData`**: `T`'s data polynomials (the Rust's `data_columns` and `put_b1`), three `K`-limbs each: `q`'s two digits (`A₀`, `A₁`: limb `l`
of `q l`'s first and second `n'` words), `P`'s digit 0 (`B₀`, `p l`), `P`'s digit 1 the constant `B₁ = b1 l`. -/
structure TData where
  q : ℕ → Array K
  p : ℕ → Array K
  b1 : ℕ → K

/-- The data word of limb `l` of group `g` at in-lane position `x` (`data_columns`' column): kind `0` reads `q`'s digit,
kind `1` digit `0` reads `B₀`, kind `1` digit `1` the constant `B₁` at position `0` of `c_hi = 0`. -/
def TData.word (dt : TData) (m l g x : ℕ) : K :=
  let run := 2 ^ kernelBits m
  let np := 2 ^ (m - 1)
  let cHi := g % 8
  let digit := g / 8 % 2
  let kind := g / 16
  if kind = 0 then (dt.q l).getD (digit * np + cHi * run + x) 0
  else if digit = 0 then (dt.p l).getD (cHi * run + x) 0
  else if cHi = 0 ∧ x = 0 then dt.b1 l else 0

/-- **`T`** (`layout.rs`'s `data_columns`, `put_b1`, `kernel_masks`): `T` in the kernel layout with partner lanes,
`2^(m+4)` words. At `a = 1`, slot `f`'s mask word where masked; at `a = 0`, slot `f < 3` its limb's data word plus
`μ` at `f ∈ {0, 2}`, slot `3` the mask `μ` (`μ κ`, `κ = (1, 0, 1, 1)`), `μ = muT g x` where masked. -/
def embed (m : ℕ) (dt : TData) (coins : RunCoins) : Array K :=
  let xb := kernelBits m
  Array.ofFn (n := 2 ^ (m + 4)) fun i ↦
    let x := i.val % 2 ^ xb
    let f := i.val / 2 ^ xb % 4
    let lane := i.val / 2 ^ (xb + 2)
    let a := lane % 2
    let g := lane / 2
    let on := masked m g x
    if a = 1 then (if on then coins.freeT g f x else 0)
    else
      let mu := if on then coins.muT g x else 0
      if f = 3 then mu
      else dt.word m (slotLimb f) g x + (if f = 1 then 0 else mu)

/-- **The copy claim's point on `T`** (`reduce`, `verifier.rs`): `s`'s coefficient coordinates `p₀ … p_{h−1}`
(`h = m − 1`), the limbs' fixed coordinates `ε₀, ε₁` and `a = 0` inserted after the first `xb`, then the digit and
kind coordinates. -/
def point (m : ℕ) (coeff : List E) (e0 e1 digit kind : E) : List E :=
  coeff.take (kernelBits m) ++ [e0, e1, 0] ++ coeff.drop (kernelBits m) ++ [digit, kind]

end MaskKer

end PcsQuotient5
