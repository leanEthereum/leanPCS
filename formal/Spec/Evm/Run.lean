module

public import Spec.Evm.Graph

/-!
# Running a graph

A PIOP contract in EIP-8141's pure context: the graph run on the calldata `claim ‖ transcript`; it returns the 40-byte
statement or reverts (`none`). This is what the compiled contract computes (`crates/evm_link/src/front.rs`'s
`compile`, `assemble.rs`'s `assemble`, the generators' `Dag::code` and entries), its arithmetic on 256-bit words:

* **the entry** (`codegen.rs`'s `compile`, `program`): it reverts unless the calldata has the graph's length, its two
  length bytes are `k, m` (one big-endian 16-bit word) and the `piop_key` (the key's bytes after the 20-byte address)
  is zero. The pure context gives no value, so the `CALLVALUE` check passes;
* **the checks**: every node of `zero` is zero, every node of `nonzero` nonzero;
* **the statement** (`Item::Statement`, `assemble.rs`'s `statement` and `pack_claim`): `h40("leanPCS-statement", …)`
  of the `given` hashes copied from calldata and each claim's hash `h40("leanPCS-claim", c)`, `c` packed from its
  fields' words: `1 ‖ n`, the root's first word, then a word of the root tail's top 8 bytes `OR` the answer's word, then
  each element's low 24 bytes. Each `h40` is SHAKE256-320 (`Frame.h40With`), which the code computes by the sponge on
  EIP-8563's `KECCAKF1600` (`evm_link::sponge::absorb`).

Straight-line code runs the same instructions on every calldata of its length, so its stack depth and gas do not
depend on the calldata, past the revert: the contract's tests run it within both (`limits.execution`), and the model
has neither. A node's value is computed once, in creation order: the order of the recorded verifier's own steps (the
code computes a node where it is first needed; its value is the same).

Keccak runs over a permutation `π` (`runWith`, the random-permutation model's form); `run` is at Keccak-f[1600].
-/

@[expose] public section

namespace Spec.Evm

open Spec.Field Spec.Keccak Spec.LeanIsa

/-- `2^256`: the EVM's words are below it. -/
def wordModulus : Nat := 2 ^ 256

/-- The word of an element `c0 + c1 y + c2 y²` of `E`: `c0 + 2^64 c1 + 2^128 c2` (`evm_link::op::word`). -/
def ofE (x : E) : Nat := x.c0.lane.toNat + 2 ^ 64 * x.c1.lane.toNat + 2 ^ 128 * x.c2.lane.toNat

/-- The element of a word's low 192 bits (what `FIELD_MUL` reads). -/
def toE (w : Nat) : E :=
  ⟨K.ofLane (w % 2 ^ 64).toUInt64, K.ofLane (w / 2 ^ 64 % 2 ^ 64).toUInt64,
    K.ofLane (w / 2 ^ 128 % 2 ^ 64).toUInt64⟩

/-- An element's word reads back as the element. -/
theorem toE_ofE (x : E) : toE (ofE x) = x := by
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := x
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
  simp only [toE, ofE]
  congr 2 <;> apply UInt64.toNat_inj.mp <;> simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat'] <;> omega

/-- An element's word is below `2^192`: its top 64 bits are zero. -/
theorem ofE_lt (x : E) : ofE x < 2 ^ 192 := by
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := x
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
  simp only [ofE]; omega

/-- A word's 32 bytes, big-endian (`MSTORE`). -/
def wordBytes (w : Nat) : Bytes := beBytes 32 w

/-- `FIELD_MUL` (the EIP draft's `MULFIELD`): the product in `E` of two words' low 192 bits. -/
def fieldMul (a b : Nat) : Nat := ofE (toE a * toE b)

/-- Membership's Frobenius code: `x ↦ c0 | c2 << 64 | (c1 + c2) << 128` on a word below `2^192`, with `hi = x >> 128`
standing for `c2`. -/
def frobWord (x : Nat) : Nat :=
  let low := 2 ^ 64 - 1
  let hi := x >>> 128
  ((((x >>> 64) &&& low) ^^^ hi) <<< 128) % wordModulus ||| (hi <<< 64) % wordModulus ||| (x &&& low)

/-- `bits v shift width`'s code: shift right, then mask to `width` bits when `width < 64`. -/
def bitsWord (v shift width : Nat) : Nat :=
  let x := v >>> shift
  if width < 64 then x &&& (2 ^ width - 1) else x

/-- `x^(2^t)`: `t` squarings. -/
def squareN (x : E) (t : Nat) : E := Nat.repeat (fun y ↦ y * y) t x

/-- **The ring switch's weight** (`ring_tower::weight_at`): the twisted products `E_k = Π_n (a_n + p_n^(2^k))` for
`k < 64`, then the map's stages from the inside, `g_k ← g_k + f_j^(2^k) g_(k + 2^j)` for `k ≡ 0 mod 2^(j+1)`;
`g_0`. -/
def weightAt (point onePlusR map : List E) : E :=
  let twisted := (List.range 64).map fun k ↦
    (point.zip onePlusR).foldl (fun acc (c, a) ↦ acc * (a + squareN c k)) 1
  let stage := fun (g : Array E) (fj : E × Nat) ↦
    let step := 2 ^ fj.2
    (List.range (64 / (2 * step))).foldl
      (fun g i ↦ g.modify (2 * step * i) (· + squareN fj.1 (2 * step * i) * g.getD (2 * step * i + step) 0)) g
  (map.zipIdx.foldl stage twisted.toArray).getD 0 0

/-- **A node's value**: a word, a Keccak-256 hash's state, or a SHAKE256-320 hash's state. -/
inductive Value where
  | word (w : Nat)
  | sponge (s : KeccakState)
  | shake (s : KeccakState)
  deriving Inhabited

/-- A value's word: a Keccak-256 hash's is its digest, big-endian (`KECCAK256`); a SHAKE256 hash's the bytes `8 .. 40`
of its rate, big-endian (`MLOAD` of the sponge buffer at 8: its low 192 bits the 40-byte digest's last 24 bytes). -/
def Value.toWord : Value → Nat
  | .word w => w
  | .sponge s => beNat ((rateBytes s).take 32)
  | .shake s => beNat (((rateBytes s).drop 8).take 32)

/-- A hash's rate (`transcript::keccak256_rate`); nothing for a word. -/
def Value.rate : Value → Bytes
  | .word _ => []
  | .sponge s | .shake s => rateBytes s

/-- A value's 40 bytes as a SHAKE256-320 chain's state: a SHAKE256 hash's digest; a word's 32 bytes otherwise (never,
in a recorded graph). -/
def Value.state : Value → Bytes
  | .shake s => (rateBytes s).take 40
  | v => wordBytes v.toWord

/-- The word of node `i` (`0` where there is none: never, in a well-formed graph). -/
def wordAt (vals : Array Value) (i : Nat) : Nat := (vals.getD i (.word 0)).toWord

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **One node's value**, from the calldata and the values of the nodes before it. -/
def stepWith (g : Graph) (data : Bytes) (vals : Array Value) : Node → m Value
  | .const x => pure (.word (ofE x))
  | .calldata offset len => pure (.word (beNat (bytesAt data offset len) % wordModulus))
  | .add a b => pure (.word (wordAt vals a ^^^ wordAt vals b))
  | .mul a b => pure (.word (fieldMul (wordAt vals a) (wordAt vals b)))
  | .frob a => pure (.word (frobWord (wordAt vals a)))
  | .seed => Value.sponge <$> keccakStateWith π (g.seedPrefix ++ bytesAt data 0 g.seedLen)
  | .hash s fr upto =>
    Value.shake <$> LeanPcs.shakeStateWith π ((vals.getD s (.word 0)).state ++ bytesAt data fr (upto - fr))
  | .absorb s scalars =>
    Value.sponge <$> keccakStateWith π ((s :: scalars).flatMap fun i ↦ wordBytes (wordAt vals i))
  | .shakeSeed => Value.shake <$> LeanPcs.shakeStateWith π (g.seedPrefix ++ bytesAt data 0 g.seedLen)
  | .shakeAbsorb s scalars =>
    Value.shake <$> LeanPcs.shakeStateWith π
      ((vals.getD s (.word 0)).state ++ scalars.flatMap fun i ↦ wordBytes (wordAt vals i))
  | .low h => pure (.word (wordAt vals h &&& (2 ^ 192 - 1)))
  | .wide h k => pure (.word (beNat (((vals.getD h (.word 0)).rate.drop (16 + 24 * k)).take 24)))
  | .bits v shift width => pure (.word (bitsWord (wordAt vals v) shift width))
  | .ringWeight k n =>
    let ops := (g.kernels.getD k []).map fun i ↦ toE (wordAt vals i)
    pure (.word (ofE (weightAt (ops.take n) ((ops.drop n).take n) ((ops.drop (2 * n)).take 6))))

/-- **Every node's value**, in creation order. -/
def evalWith (g : Graph) (data : Bytes) : m (Array Value) :=
  g.nodes.foldlM (fun vals node ↦ vals.push <$> stepWith π g data vals node) #[]

/-- The entry's checks: the calldata's length, the claim's two length bytes `k, m`, a zero `piop_key`. -/
def entryOk (g : Graph) (data : Bytes) : Bool :=
  data.length == g.inputLen && beNat (bytesAt data 0 2) == 256 * g.keyLen + g.msgLen &&
    beNat (bytesAt data 22 (g.keyLen - 20)) == 0

/-- A word's value. -/
def wordValue (data : Bytes) (vals : Array Value) : Word → Nat
  | .node i => wordAt vals i
  | .const w => w % wordModulus
  | .calldata offset => beNat (bytesAt data offset 32)

/-- **A claim's bytes** as the contract packs them (`pack_claim`): `1 ‖ n`, the root head's word, the word of the
root tail's top 8 bytes `OR` the answer's word, each coordinate's and the value's low 24 bytes. -/
def claimBytes (data : Bytes) (vals : Array Value) (c : Claim) : Bytes :=
  let w := wordValue data vals
  [Frame.version, c.point.length.toUInt8] ++ wordBytes (w c.rootHead) ++
    wordBytes ((w c.rootTail >>> 192 <<< 192) ||| w c.ood) ++
    (c.point ++ [c.value]).flatMap fun x ↦ (wordBytes (w x)).drop 8

/-- **The graph run on calldata** over `π`: `some statement` if the entry's and every check passes, `none` (revert)
otherwise. -/
def runWith (g : Graph) (data : Bytes) : m (Option Bytes) := do
  if !entryOk g data then return none
  let vals ← evalWith π g data
  if !(g.zero.all fun i ↦ wordAt vals i == 0) || !(g.nonzero.all fun i ↦ wordAt vals i != 0) then return none
  let hashes ← g.claims.mapM fun c ↦ Frame.claimHashWith π (claimBytes data vals c)
  some <$> Frame.h40With π Frame.statementTag (bytesAt data g.given.1 (40 * g.given.2) ++ hashes.flatten)

/-- **`LEANPCS_VERIFIER`** on a proof frame's `data` over `π`, its PIOP contract `contract` (EIP-8141's pure context;
`evm_link::machine::Chain::leanpcs_verifier`): the draft's `proof_start`, then the contract run on
`claim ‖ transcript`; it accepts iff the run returns exactly the frame's statement. The machine's other rejections
(the address of a precompile, of the verifier, of empty or delegated code; too little gas) are about which code
`contract` is, and the block proves the statement (`Frame.blockProves`). -/
def leanPcsVerifierWith (contract : Bytes → m (Option Bytes)) (data : Bytes) : m Bool :=
  match Frame.piopInput data, Frame.statement data with
  | some input, some s => (· == some s) <$> contract input
  | _, _ => pure false

end With

/-- **The graph run on calldata**: `runWith` at Keccak-f[1600]. -/
def run (graph : Graph) (calldata : Bytes) : Option Bytes := Id.run (runWith keccakPerm graph calldata)

/-- **The outcome** of a call: it returns data or reverts. -/
inductive Outcome where
  | revert
  | returned (data : Bytes)
  deriving Inhabited, DecidableEq

/-- The outcome of a call of the contract of `graph` (`run`). -/
def call (graph : Graph) (calldata : Bytes) : Outcome :=
  match run graph calldata with
  | some data => .returned data
  | none => .revert

/-- `LEANPCS_VERIFIER` at Keccak-f[1600], its PIOP contract a pure function. -/
def leanPcsVerifier (contract : Bytes → Option Bytes) (data : Bytes) : Bool :=
  Id.run (leanPcsVerifierWith (m := Id) (fun input ↦ pure (contract input)) data)

end Spec.Evm

end
