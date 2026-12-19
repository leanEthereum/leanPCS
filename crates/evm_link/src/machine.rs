// Part of this repository; merged from crates/membership/evm/src/machine.rs (adapted from leanVM
// (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6: revm with `FIELD_MUL`)
// and crates/leanvm/statement/src/evm/machine.rs (adapted from it): EIP-8141's frame introspection over a frame of PCS
// claims, a `Chain` that deploys or installs contracts and keeps their storage across transactions, and every
// instruction's gas. MIT OR Apache-2.0; see AGENTS.md.
//! The EVM the contracts run on in tests: revm with `FIELD_MUL`, EIP-8141's frame introspection over a transaction's
//! frame of PCS claims, and per-instruction gas.
//!
//! # PCS claims
//!
//! A transaction declares the claims its contract checks in frames of PCS claims (the EIP draft,
//! `eip-draft_leanPCS.md`, as changed 2026-12-19, `docs/night/listhash.md`): EIP-8288 dependency verification frames,
//! each of `data` `PCS_SCHEME` then one payload, `K320` of its list of claims, their encodings concatenated
//! ([`crate::wire`], 40 bytes, [`crate::wire::LEAN_PAYLOAD_BYTES`]), which the block's aggregated proof proves: the
//! frame is valid iff its payload is `K320` of a list of claims each proven by its opening. The contract finds them
//! with EIP-8141's introspection, which this machine has: `FRAMEPARAM` (`0xb3`, 2 gas; the mode and the length of
//! `data`) and `FRAMEDATALOAD` (`0xb1`, 3 gas). [`PcsFrame`] is a transaction's frames of PCS claims, standing for a
//! block that proves their claims.
//!
//! **Gas.** A transaction with PCS claims pays a flat `pcs_gas = 5,000` ([`pcs_gas`]), however many claims and frames,
//! apart from what this machine measures, and each of its frames of PCS claims is `1 + 40` bytes of the transaction.
//! Under EIP-8141 a frame transaction pays the larger of its standard gas (16 a nonzero byte and 4 a zero byte of its
//! frames' data, plus execution) and its floor (64 a byte, EIP-7976), the EIP draft adding `pcs_gas` to both
//! ([`frame_tx_gas`]).

use std::cell::RefCell;

use primitives::field::F192;
use revm::bytecode::Bytecode;
use revm::context::result::{ExecutionResult, Output};
use revm::context::{Context, TxEnv};
use revm::database::{CacheDB, EmptyDB};
use revm::handler::{MainBuilder, MainContext};
use revm::inspector::{InspectCommitEvm, Inspector};
use revm::interpreter::interpreter_types::{InputsTr, InterpreterTypes, Jumps, MemoryTr, StackTr};
use revm::interpreter::{CallInputs, CallOutcome, InstructionContext, InstructionResult, Interpreter, gas};
use revm::primitives::hardfork::SpecId;
use revm::primitives::{Address, Bytes, TxKind, U256, keccak256};
use revm::state::AccountInfo;

use crate::op::{DEP_VERIFY_FRAME_MODE, FIELD_MUL, FRAMEDATALOAD, FRAMEPARAM, FRAMEPARAM_LEN, FRAMEPARAM_MODE, KECCAK256, PCS_SCHEME};

/// The gas of `FIELD_MUL` (the EIP draft's `MULFIELD`), of EIP-8141's `FRAMEDATALOAD` and `FRAMEPARAM`.
pub const FIELD_MUL_GAS: u64 = 10;
const FRAMEDATALOAD_GAS: u64 = 3;
const FRAMEPARAM_GAS: u64 = 2;

/// The index of the transaction's frame of PCS claims the contracts' calldata names: the first frame.
pub const PCS_FRAME: u8 = 0;

/// Where [`call`] installs a contract.
pub const VERIFIER: Address = Address::with_last_byte(0xc0);
/// Who calls contracts, unless said otherwise.
pub const CALLER: Address = Address::with_last_byte(0xca);
/// Who deploys contracts.
pub const DEPLOYER: Address = Address::with_last_byte(0xde);

fn element(word: U256) -> F192 {
    let [c0, c1, c2, _] = word.into_limbs();
    F192::new(c0, c1, c2)
}

/// Pops two words and pushes the product of their low 192 bits as elements of `GF(2^192)`.
fn field_mul<W: InterpreterTypes, H: ?Sized>(context: InstructionContext<'_, H, W>) {
    gas!(context.interpreter, FIELD_MUL_GAS);
    let Some(([a], b)) = context.interpreter.stack.popn_top() else {
        context.interpreter.halt(InstructionResult::StackUnderflow);
        return;
    };
    let product = element(a) * element(*b);
    *b = U256::from_limbs([product.c0, product.c1, product.c2, 0]);
}

/// A frame as EIP-8141's introspection shows it: its mode and its `data`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    pub mode: u8,
    pub data: Vec<u8>,
}

/// A frame payload: `K320(list) = keccak256(list || 0x00) || keccak256(list || 0x01)[0..8]`, 40 bytes, of a list of
/// claims (their encodings concatenated).
pub fn k320(list: &[u8]) -> Vec<u8> {
    let h = |b: u8| keccak256([list, &[b]].concat()).0;
    [&h(0)[..], &h(1)[..8]].concat()
}

/// A transaction's frames of PCS claims, standing for a block that proves their claims: each frame's `data` is its
/// scheme then [`k320`] of its list of claims (encoded PCS claims, [`crate::wire`], concatenated), or its scheme alone
/// for an empty list. They are the transaction's first frames ([`PCS_FRAME`] the first) unless [`PcsFrame::before`]
/// puts frames before them; [`PcsFrame::mode`] and [`PcsFrame::scheme`] make them another kind of frame, for tests.
#[derive(Clone, Debug)]
pub struct PcsFrame {
    /// Each frame's list of claims, in order.
    lists: Vec<Vec<Vec<u8>>>,
    /// The frames (among `lists`) whose payload the contract reads as public data (π2's, of π1's claims hashed in its
    /// circuit), not as a list's check: [`Outcome::claims`] leaves their reads out.
    pub read: Vec<usize>,
    /// The transaction's frames before them.
    pub before: Vec<Frame>,
    /// Their mode, `DEP_VERIFY_FRAME_MODE`.
    pub mode: u8,
    /// Their first byte, `PCS_SCHEME`.
    pub scheme: u8,
}

impl Default for PcsFrame {
    fn default() -> Self {
        Self {
            lists: Vec::new(),
            read: Vec::new(),
            before: Vec::new(),
            mode: DEP_VERIFY_FRAME_MODE,
            scheme: PCS_SCHEME,
        }
    }
}

impl PcsFrame {
    /// One frame declaring the list of these claims (encoded), in order.
    pub fn k320(claims: impl IntoIterator<Item = Vec<u8>>) -> Self {
        Self {
            lists: vec![claims.into_iter().collect()],
            ..Self::default()
        }
    }

    /// Frames declaring these lists of claims (encoded), in order, a frame a list.
    pub fn lists(lists: impl IntoIterator<Item = Vec<Vec<u8>>>) -> Self {
        Self {
            lists: lists.into_iter().collect(),
            ..Self::default()
        }
    }

    /// Declare a claim (its encoding) at the end of the last frame's list (of a new frame if there is none).
    pub fn declare(&mut self, claim: Vec<u8>) {
        if self.lists.is_empty() {
            self.lists.push(Vec::new());
        }
        self.lists.last_mut().expect("a frame").push(claim);
    }

    /// A frame more, after the others, declaring the list of these claims.
    pub fn then(&mut self, claims: impl IntoIterator<Item = Vec<u8>>) {
        self.lists.push(claims.into_iter().collect());
    }

    /// The claims declared, in order: each frame's list, frame after frame.
    pub fn claims(&self) -> Vec<Vec<u8>> {
        self.lists.concat()
    }

    /// Each frame's list of claims.
    pub fn frame_lists(&self) -> &[Vec<Vec<u8>>] {
        &self.lists
    }

    /// Frame `k`'s `data`: its scheme, then `K320` of its list (nothing for an empty list).
    pub fn frame_data(&self, k: usize) -> Vec<u8> {
        let list = &self.lists[k];
        let mut data = vec![self.scheme];
        if !list.is_empty() {
            data.extend(k320(&list.concat()));
        }
        data
    }

    /// The frames' `data`, concatenated: what the transaction's frames of PCS claims take of it (`1 + 40` bytes a
    /// frame).
    pub fn data(&self) -> Vec<u8> {
        (0..self.lists.len()).flat_map(|k| self.frame_data(k)).collect()
    }

    /// The transaction's frames: those before them, then them.
    pub fn frames(&self) -> Vec<Frame> {
        let mut frames = self.before.clone();
        frames.extend((0..self.lists.len()).map(|k| Frame {
            mode: self.mode,
            data: self.frame_data(k),
        }));
        frames
    }

    /// The gas of a frame transaction of a verifying call of `calldata` and `execution` with these frames
    /// ([`frame_tx_gas`]).
    pub fn tx_gas(&self, calldata: &[u8], execution: u64) -> FrameTxGas {
        frame_tx_gas(calldata, execution, &self.data(), !self.lists.is_empty())
    }
}

/// The EIP draft's PCS gas ([`crate::frame::PCS_GAS`]).
pub use crate::frame::PCS_GAS;

/// A transaction's intrinsic gas for its PCS claims (the EIP draft): [`PCS_GAS`] if it has any.
pub fn pcs_gas(has_claims: bool) -> u64 {
    if has_claims { PCS_GAS } else { 0 }
}

/// Bytes at the standard rate: 16 gas a nonzero byte, 4 a zero byte.
pub fn calldata_gas(data: &[u8]) -> u64 {
    data.iter().map(|&byte| if byte == 0 { 4 } else { 16 }).sum()
}

pub use crate::frame::FrameTxGas;

/// [`FrameTxGas`] of a verifying call: `calldata`, its `execution`, and its frames of PCS claims ([`PcsFrame::data`],
/// and whether it has claims; an empty `pcs_data` and `false` for none).
pub fn frame_tx_gas(calldata: &[u8], execution: u64, pcs_data: &[u8], has_claims: bool) -> FrameTxGas {
    let pcs = pcs_gas(has_claims);
    let standard = calldata_gas(calldata) + calldata_gas(pcs_data) + execution + pcs;
    let floor = 64 * (calldata.len() + pcs_data.len()) as u64 + pcs;
    FrameTxGas {
        standard,
        floor,
        total: standard.max(floor),
    }
}

/// A legacy transaction's gas (a deployment, `setIndexCommitment`): its base cost, then the larger of its calldata at
/// the standard rate plus `execution`, and of its calldata at EIP-7976's floor, 64 gas a byte.
pub fn transaction_gas(calldata: &[u8], execution: u64) -> u64 {
    21_000 + (calldata_gas(calldata) + execution).max(64 * calldata.len() as u64)
}

/// Where the EIP draft's `LEANPCS_VERIFIER` is (TBD there): a claim-only address, not a precompile.
pub const LEANPCS_VERIFIER: Address = Address::with_last_byte(0x12);

/// What `LEANPCS_VERIFIER` did with a proof frame ([`Chain::leanpcs_verifier`]).
#[derive(Debug)]
pub struct Verification {
    /// Whether the PIOP returned exactly the frame's statement.
    pub accepted: bool,
    /// The PIOP's run, if the frame got that far.
    pub outcome: Option<Outcome>,
}

/// The instructions that halt exceptionally in EIP-8141's pure context: `ADDRESS` to `CALLER`, `GASPRICE` to
/// `EXTCODECOPY`, `EXTCODEHASH`, `BLOCKHASH` to `SLOTNUM`, `SLOAD`, `TLOAD`, `APPROVE`, `TXPARAM` to `HASCLAIM`; `CALL`,
/// `CALLCODE`, `DELEGATECALL`, `STATICCALL` (allowed there to a stateless precompile: not here); and what
/// `STATICCALL` forbids, `SSTORE`, `TSTORE`, `LOG0` to `LOG4`, `CREATE`, `CREATE2`, `SELFDESTRUCT`.
pub const PURE_HALTS: &[u8] = &[
    0x30, 0x31, 0x32, 0x33, 0x3a, 0x3b, 0x3c, 0x3f, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a,
    0x4b, 0x54, 0x5c, 0xaa, 0xb0, 0xb1, 0xb2, 0xb3, 0xb4, 0xf1, 0xf2, 0xf4, 0xfa, 0x55, 0x5d, 0xa0, 0xa1, 0xa2, 0xa3,
    0xa4, 0xf0, 0xf5, 0xff,
];

/// An instruction that halts exceptionally.
fn halt<W: InterpreterTypes, H: ?Sized>(context: InstructionContext<'_, H, W>) {
    context.interpreter.halt(InstructionResult::InvalidFEOpcode);
}

/// The running transaction's frames, and what its contract hashed and checked.
#[derive(Default)]
struct Running {
    frames: Vec<Frame>,
    /// The frames (the transaction's indices) whose payload is read as public data ([`PcsFrame::read`]).
    read: Vec<usize>,
    /// The bytes the last `KECCAK256` hashed.
    last: Vec<u8>,
    /// Before each read of a payload that is not public data, what the last `KECCAK256` hashed, split into its claims:
    /// the claims the contract checked.
    checked: Vec<Vec<u8>>,
}

thread_local! {
    static RUNNING: RefCell<Running> = RefCell::default();
}

/// `FRAMEPARAM`: the mode (`0x02`) or the length of `data` (`0x04`) of a frame of the transaction; another parameter,
/// or a frame it does not have, halts.
fn frame_param<W: InterpreterTypes, H: ?Sized>(context: InstructionContext<'_, H, W>) {
    gas!(context.interpreter, FRAMEPARAM_GAS);
    let Some(([index], param)) = context.interpreter.stack.popn_top() else {
        context.interpreter.halt(InstructionResult::StackUnderflow);
        return;
    };
    let value = RUNNING.with_borrow(|running| {
        let frame = running.frames.get(usize::try_from(index).ok()?)?;
        match u8::try_from(*param).ok()? {
            FRAMEPARAM_MODE => Some(U256::from(frame.mode)),
            FRAMEPARAM_LEN => Some(U256::from(frame.data.len())),
            _ => None,
        }
    });
    match value {
        Some(value) => *param = value,
        None => context.interpreter.halt(InstructionResult::InvalidFEOpcode),
    }
}

/// `FRAMEDATALOAD`: the word of a frame's `data` at an offset, zero past its end, as `CALLDATALOAD`; a frame the
/// transaction does not have halts. A read of a payload's first word (a frame's `data` from its second byte) that is
/// not public data ([`PcsFrame::read`]) keeps what the last `KECCAK256` hashed, split into its claims, as the claims
/// checked.
fn frame_data_load<W: InterpreterTypes, H: ?Sized>(context: InstructionContext<'_, H, W>) {
    gas!(context.interpreter, FRAMEDATALOAD_GAS);
    let Some(([offset], index)) = context.interpreter.stack.popn_top() else {
        context.interpreter.halt(InstructionResult::StackUnderflow);
        return;
    };
    let offset = usize::try_from(offset).unwrap_or(usize::MAX);
    let word = RUNNING.with_borrow_mut(|running| {
        let frame = usize::try_from(*index).ok()?;
        let data = &running.frames.get(frame)?.data;
        let mut word = [0u8; 32];
        if offset < data.len() {
            let n = 32.min(data.len() - offset);
            word[..n].copy_from_slice(&data[offset..offset + n]);
        }
        // A list checked at its payload's first word; its last hash was of the list and its suffix.
        if offset == crate::wire::PAYLOAD_AT && !running.read.contains(&frame) {
            let mut last = running.last.clone();
            last.pop();
            match crate::wire::split_claims(&last) {
                Some(claims) => running.checked.extend(claims.into_iter().map(<[u8]>::to_vec)),
                None => running.checked.push(last),
            }
        }
        Some(U256::from_be_bytes(word))
    });
    match word {
        Some(word) => *index = word,
        None => context.interpreter.halt(InstructionResult::InvalidFEOpcode),
    }
}

/// `KECCAK256`, as revm's, keeping the bytes it hashed.
fn keccak256_keeping<W: InterpreterTypes, H: ?Sized>(context: InstructionContext<'_, H, W>) {
    let Some([offset, len]) = context.interpreter.stack.popn() else {
        context.interpreter.halt(InstructionResult::StackUnderflow);
        return;
    };
    let Ok(len) = usize::try_from(len) else {
        context.interpreter.halt(InstructionResult::InvalidOperandOOG);
        return;
    };
    match gas::keccak256_cost(len) {
        Some(cost) if context.interpreter.gas.record_cost(cost) => {}
        _ => {
            context.interpreter.halt(InstructionResult::OutOfGas);
            return;
        }
    }
    let bytes = if len == 0 {
        Vec::new()
    } else {
        let Ok(from) = usize::try_from(offset) else {
            context.interpreter.halt(InstructionResult::InvalidOperandOOG);
            return;
        };
        if !context.interpreter.resize_memory(from, len) {
            context.interpreter.halt(InstructionResult::MemoryOOG);
            return;
        }
        context.interpreter.memory.slice_len(from, len).to_vec()
    };
    let hash = keccak256(&bytes);
    RUNNING.with_borrow_mut(|running| running.last = bytes);
    let _ = context.interpreter.stack.push(U256::from_be_bytes(hash.0));
}

/// A call frame being run: whose code, and its last instruction started (its pc and the gas left then).
struct FrameGas {
    code: Address,
    last: Option<(usize, u64)>,
    /// The gas left after its last instruction ran (for the one that ends it).
    end: u64,
    /// Gas its finished calls' frames spent since its last instruction started, which that instruction's drop holds.
    children: u64,
    /// Gas attributed to its instructions and to its calls' frames.
    total: u64,
}

impl FrameGas {
    fn new(code: Address) -> Self {
        Self {
            code,
            last: None,
            end: 0,
            children: 0,
            total: 0,
        }
    }
}

/// The gas of each instruction, by the code it is in and its program counter: what its frame's gas left drops by
/// between the start of the instruction and the start of the next, less what the frames of its calls spent (a call
/// of a precompile runs no instructions: its gas is the call's).
#[derive(Default)]
struct GasByPc {
    sizes: Vec<(Address, usize)>,
    gas: Vec<(Address, Vec<u64>)>,
    frames: Vec<FrameGas>,
}

impl GasByPc {
    fn charge(&mut self, code: Address, pc: usize, gas: u64) {
        let at = match self.gas.iter().position(|(address, _)| *address == code) {
            Some(at) => at,
            None => {
                let size = self
                    .sizes
                    .iter()
                    .find(|(address, _)| *address == code)
                    .map_or(0, |s| s.1);
                self.gas.push((code, vec![0; size + 1]));
                self.gas.len() - 1
            }
        };
        let counts = &mut self.gas[at].1;
        if counts.len() <= pc {
            counts.resize(pc + 1, 0);
        }
        counts[pc] += gas;
    }

    /// The frame on top ended: its last instruction's gas, and its total to its caller's.
    fn finish(&mut self) {
        let frame = self.frames.pop().expect("a frame");
        let mut total = frame.total;
        if let Some((pc, before)) = frame.last {
            let gas = before - frame.end - frame.children;
            self.charge(frame.code, pc, gas);
            total += gas + frame.children;
        }
        if let Some(caller) = self.frames.last_mut() {
            caller.children += total;
        }
    }
}

impl<CTX, INTR: InterpreterTypes> Inspector<CTX, INTR> for GasByPc {
    fn step(&mut self, interp: &mut Interpreter<INTR>, _context: &mut CTX) {
        let (pc, left) = (interp.bytecode.pc(), interp.gas.remaining());
        let code = interp
            .input
            .bytecode_address()
            .copied()
            .unwrap_or_else(|| interp.input.target_address());
        if self.frames.is_empty() {
            self.frames.push(FrameGas::new(code));
        }
        let frame = self.frames.last_mut().expect("a frame");
        frame.code = code;
        let previous = frame.last.replace((pc, left));
        let children = std::mem::take(&mut frame.children);
        if let Some((last, before)) = previous {
            let gas = before - left - children;
            frame.total += gas + children;
            self.charge(code, last, gas);
        }
    }

    fn step_end(&mut self, interp: &mut Interpreter<INTR>, _context: &mut CTX) {
        if let Some(frame) = self.frames.last_mut() {
            frame.end = interp.gas.remaining();
        }
    }

    fn call(&mut self, _context: &mut CTX, inputs: &mut CallInputs) -> Option<CallOutcome> {
        self.frames.push(FrameGas::new(inputs.bytecode_address));
        None
    }

    fn call_end(&mut self, _context: &mut CTX, _inputs: &CallInputs, _outcome: &mut CallOutcome) {
        self.finish();
    }
}

/// What a transaction did.
#[derive(Debug)]
pub struct Outcome {
    /// What it returned (a creation: the code it deployed), or `None` if it reverted or halted.
    pub output: Option<Vec<u8>>,
    /// The gas of its execution: the transaction's without its base cost, its calldata, its frames' `data` and its
    /// claims' intrinsic gas ([`pcs_gas`]). A creation's includes its 32,000, its init code's 2 a word and its
    /// code's deposit, 200 a byte.
    pub execution: u64,
    /// Each instruction's gas, by program counter, of the code called.
    pub gas_by_pc: Vec<u64>,
    /// The same, of every code that ran, by its address.
    pub gas_by_code: Vec<(Address, Vec<u64>)>,
    /// The claims it checked against its frames of PCS claims, in order: what it hashed before each payload read, split
    /// into its claims.
    pub claims: Vec<Vec<u8>>,
}

impl Outcome {
    /// Whether it returned the word 1: a verifying contract's acceptance (`abi.encode(true)`).
    pub fn attests(&self) -> bool {
        self.output.as_deref() == Some(&crate::op::word([1, 0, 0])[..])
    }
}

/// Call `code`, installed at [`VERIFIER`] with storage `storage` (slot, word), with `calldata`, from [`CALLER`], in a
/// transaction whose frame of PCS claims is `pcs`; the transaction starts cold (EIP-2929).
pub fn call(code: &[u8], storage: &[(u8, [u8; 32])], calldata: &[u8], pcs: &PcsFrame) -> Outcome {
    let mut chain = Chain::default();
    chain.install(VERIFIER, code);
    for &(slot, word) in storage {
        chain.store(VERIFIER, slot, word);
    }
    chain.call(VERIFIER, calldata, pcs)
}

/// The accounts transactions run on, kept across them.
#[derive(Clone, Default)]
pub struct Chain {
    db: CacheDB<EmptyDB>,
}

impl Chain {
    /// Put `code` at `address`, as if deployed.
    pub fn install(&mut self, address: Address, code: &[u8]) {
        let account = AccountInfo::default().with_code(Bytecode::new_raw(Bytes::copy_from_slice(code)));
        self.db.insert_account_info(address, account);
    }

    pub fn store(&mut self, address: Address, slot: u8, word: [u8; 32]) {
        self.db
            .insert_account_storage(address, U256::from(slot), U256::from_be_bytes(word))
            .expect("an account");
    }

    /// The code at `address`.
    pub fn code(&self, address: Address) -> Vec<u8> {
        let account = self.db.cache.accounts.get(&address);
        let code = account.and_then(|account| account.info.code.as_ref());
        code.map_or_else(Vec::new, |code| code.original_byte_slice().to_vec())
    }

    /// The word in storage slot `slot` of the account at `address`.
    pub fn storage(&self, address: Address, slot: u8) -> [u8; 32] {
        let account = self.db.cache.accounts.get(&address);
        let word = account.and_then(|account| account.storage.get(&U256::from(slot)).copied());
        word.unwrap_or_default().to_be_bytes()
    }

    /// Deploy `init_code` by a transaction from [`DEPLOYER`] (EIP-170's and EIP-3860's limits enforced): the address,
    /// unless the creation failed, and the transaction's outcome.
    pub fn deploy(&mut self, init_code: &[u8]) -> (Option<Address>, Outcome) {
        let (outcome, created) = self.run(DEPLOYER, TxKind::Create, init_code, U256::ZERO, &PcsFrame::default());
        (created, outcome)
    }

    /// Send `calldata` and `value` wei from `from` to `to`, in a transaction whose frame of PCS claims is `pcs`, and
    /// keep what it changes.
    pub fn transact(&mut self, from: Address, to: Address, calldata: &[u8], value: U256, pcs: &PcsFrame) -> Outcome {
        self.run(from, TxKind::Call(to), calldata, value, pcs).0
    }

    /// The same from [`CALLER`] with no value, leaving the chain as it was.
    pub fn call(&self, to: Address, calldata: &[u8], pcs: &PcsFrame) -> Outcome {
        self.clone().transact(CALLER, to, calldata, U256::ZERO, pcs)
    }

    /// Run a transaction from `from`, sending `value` wei, whose frame of PCS claims is `pcs`, and keep what it
    /// changes; and the address of the contract it created, if any. Each transaction starts cold (EIP-2929): its
    /// first `SLOAD` of a slot costs 2,100.
    pub fn run(&mut self, from: Address, to: TxKind, data: &[u8], value: U256, pcs: &PcsFrame) -> (Outcome, Option<Address>) {
        self.execute(from, to, data, value, pcs, None)
    }

    /// EIP-8141's pure context (its "Pure Context"): run `piop`'s code on `input` with exactly `gas`, the
    /// instructions that read the call's context, other accounts, the chain, the block, the transaction or storage,
    /// and those `STATICCALL` forbids, halting exceptionally ([`PURE_HALTS`]; a `STATICCALL` halts too, even of a
    /// precompile: no PIOP here calls one). The outcome's `execution` is the code's gas, without a call's.
    pub fn execute_pure(&self, piop: Address, input: &[u8], gas: u64) -> Outcome {
        self.clone()
            .execute(CALLER, TxKind::Call(piop), input, U256::ZERO, &PcsFrame::default(), Some(gas))
            .0
    }

    /// The EIP draft's `LEANPCS_VERIFIER` on a leanPCS proof frame's `data` ([`crate::frame`]) with the frame's gas
    /// `gas`: the draft's `proof_start`, the PIOP contract `piop = data[2..22]` (not a precompile nor the verifier, not
    /// empty nor delegated code) charged `COLD_ACCOUNT_ACCESS`, run in the pure context ([`Self::execute_pure`]) on
    /// the claim and the transcript (the statement left out) with the rest of the gas; it accepts iff the run succeeds
    /// and returns exactly the 40 bytes of the statement. The statement itself is the block's to prove
    /// ([`crate::frame::block_proves`]).
    pub fn leanpcs_verifier(&self, data: &[u8], gas: u64) -> Verification {
        use crate::frame::{COLD_ACCOUNT_ACCESS, STATEMENT_BYTES, proof_start};
        let rejected = Verification {
            accepted: false,
            outcome: None,
        };
        let Some(end) = proof_start(data) else {
            return rejected;
        };
        let piop = Address::from_slice(&data[2..22]);
        let code = self.code(piop);
        let precompile = piop.0[..19] == [0; 19] && piop.0[19] <= 0x11;
        if precompile || piop == LEANPCS_VERIFIER || gas < COLD_ACCOUNT_ACCESS || code.is_empty() || code.starts_with(&[0xef, 0x01, 0x00]) {
            return rejected;
        }
        let (statement, transcript) = data[end..].split_at(STATEMENT_BYTES);
        let input = [&data[..end], transcript].concat();
        let outcome = self.execute_pure(piop, &input, gas - COLD_ACCOUNT_ACCESS);
        Verification {
            accepted: outcome.output.as_deref() == Some(statement),
            outcome: Some(outcome),
        }
    }

    /// The gas a leanPCS proof frame of `data` needs, its `limits.execution`: `COLD_ACCOUNT_ACCESS` and what its PIOP
    /// spends ([`Self::execute_pure`] with all the gas it may want), or `None` if [`crate::frame::proof_start`] rejects
    /// it.
    pub fn proof_frame_execution(&self, data: &[u8]) -> Option<u64> {
        use crate::frame::{COLD_ACCOUNT_ACCESS, STATEMENT_BYTES, proof_start};
        let end = proof_start(data)?;
        let input = [&data[..end], &data[end + STATEMENT_BYTES..]].concat();
        let outcome = self.execute_pure(Address::from_slice(&data[2..22]), &input, 30_000_000);
        Some(COLD_ACCOUNT_ACCESS + outcome.execution)
    }

    fn execute(
        &mut self,
        from: Address,
        to: TxKind,
        data: &[u8],
        value: U256,
        pcs: &PcsFrame,
        pure: Option<u64>,
    ) -> (Outcome, Option<Address>) {
        // Senders have funds for the value; gas is free.
        let nonce = self.db.cache.accounts.get(&from).map_or(0, |account| account.info.nonce);
        let balance = U256::from(10u64.pow(18));
        self.db.insert_account_info(from, AccountInfo::from_balance(balance).with_nonce(nonce));
        let mut inspector = GasByPc::default();
        for (address, account) in &self.db.cache.accounts {
            let size = account.info.code.as_ref().map_or(0, |code| code.original_byte_slice().len());
            inspector.sizes.push((*address, size));
        }
        let tx = TxEnv::builder()
            .caller(from)
            .nonce(nonce)
            .kind(to)
            .value(value)
            .data(Bytes::copy_from_slice(data))
            .gas_limit(pure.map_or(100_000_000, |gas| 21_000 + calldata_gas(data) + gas))
            .build()
            .expect("a transaction");
        RUNNING.set(Running {
            frames: pcs.frames(),
            read: pcs.read.iter().map(|&k| pcs.before.len() + k).collect(),
            ..Running::default()
        });
        // Cancun has no calldata floor, so the gas it reports separates into calldata and execution.
        let mut evm = Context::mainnet()
            .with_db(&mut self.db)
            .modify_cfg_chained(|cfg| cfg.spec = SpecId::CANCUN)
            .modify_block_chained(|block| block.gas_limit = u64::MAX)
            .build_mainnet_with_inspector(inspector);
        evm.instruction.insert_instruction(FIELD_MUL, field_mul);
        evm.instruction.insert_instruction(FRAMEPARAM, frame_param);
        evm.instruction.insert_instruction(FRAMEDATALOAD, frame_data_load);
        evm.instruction.insert_instruction(KECCAK256, keccak256_keeping);
        if pure.is_some() {
            for &op in PURE_HALTS {
                evm.instruction.insert_instruction(op, halt);
            }
        }
        let result = evm.inspect_tx_commit(tx).expect("a valid transaction");
        let mut inspector = std::mem::take(&mut evm.inspector);
        let claims = RUNNING.take().checked;
        while !inspector.frames.is_empty() {
            inspector.finish();
        }
        let gas_by_pc = match to {
            TxKind::Call(to) => inspector.gas.iter().find(|(address, _)| *address == to).map(|(_, gas)| gas.clone()),
            TxKind::Create => None,
        };
        // The base cost and the calldata at the standard rate (Cancun's intrinsic gas), the rest execution.
        let execution = result.gas_used() - 21_000 - calldata_gas(data);
        let (output, created) = match result {
            ExecutionResult::Success {
                output: Output::Call(output),
                ..
            } => (Some(output.to_vec()), None),
            ExecutionResult::Success {
                output: Output::Create(output, created),
                ..
            } => (Some(output.to_vec()), created),
            _ => (None, None),
        };
        let outcome = Outcome {
            output,
            execution,
            gas_by_pc: gas_by_pc.unwrap_or_default(),
            gas_by_code: inspector.gas,
            claims,
        };
        (outcome, created)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A frame of PCS claims: its scheme byte, then `K320` of its claims concatenated, after the frames before it; a
    /// second frame after it; the claims split back from a list.
    #[test]
    fn frame_data_is_the_lists_payload() {
        let mut pcs = PcsFrame::k320([vec![1, 2, 3]]);
        pcs.declare(Vec::new());
        pcs.declare(vec![4]);
        let data = pcs.data();
        assert_eq!(data.len(), 1 + 40);
        assert_eq!(data[0], PCS_SCHEME);
        assert_eq!(&data[1..33], &keccak256([1, 2, 3, 4, 0]).0[..]);
        assert_eq!(&data[33..41], &keccak256([1, 2, 3, 4, 1]).0[..8]);
        pcs.then([vec![5]]);
        assert_eq!(pcs.data().len(), 2 * (1 + 40));
        assert_eq!(&pcs.data()[42..74], &keccak256([5, 0]).0[..]);
        assert_eq!(pcs.claims(), [vec![1, 2, 3], vec![], vec![4], vec![5]]);
        pcs.before.push(Frame { mode: 0, data: vec![7] });
        let frames = pcs.frames();
        assert_eq!(frames.len(), 3);
        assert_eq!(frames[1], Frame { mode: DEP_VERIFY_FRAME_MODE, data });
        assert_eq!((pcs_gas(false), pcs_gas(true)), (0, 5_000));
        assert_eq!(PcsFrame::k320([]).data(), [PCS_SCHEME]);
        let claim = |n: u8| [&[1, n][..], &vec![n; crate::wire::lean_claim_len(n as usize) - 2]].concat();
        let list = [claim(3), claim(1), claim(32)].concat();
        let split = crate::wire::split_claims(&list).expect("a list");
        assert_eq!(split, [&claim(3)[..], &claim(1)[..], &claim(32)[..]]);
        assert_eq!(crate::wire::split_claims(&list[..list.len() - 1]), None);
        assert_eq!(crate::wire::split_claims(&[1, 33]), None);
    }
}
