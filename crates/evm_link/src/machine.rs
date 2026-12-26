// Part of this repository; merged from crates/membership/evm/src/machine.rs (adapted from leanVM
// (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6: revm with `FIELD_MUL`)
// and crates/leanvm/statement/src/evm/machine.rs (adapted from it): a `Chain` that deploys or installs contracts and
// keeps their storage across transactions, every instruction's gas, and the EIP draft's `LEANPCS_VERIFIER` in
// EIP-8141's pure context. MIT OR Apache-2.0; see AGENTS.md.
//! The EVM the contracts run on in tests: revm with `FIELD_MUL` and EIP-8563's `KECCAKF1600`, the EIP draft's
//! `LEANPCS_VERIFIER` ([`Chain::leanpcs_verifier`]: a leanPCS proof frame's PIOP contract run in EIP-8141's pure
//! context), and per-instruction gas.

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
use revm::primitives::{Address, Bytes, TxKind, U256};
use revm::state::AccountInfo;

use crate::frame::{COLD_ACCOUNT_ACCESS, STATEMENT_BYTES, proof_start};
use crate::op::{FIELD_MUL, KECCAKF1600};

pub use crate::frame::{FrameTxGas, PCS_GAS};

/// The gas of `FIELD_MUL` (the EIP draft's `MULFIELD`).
pub const FIELD_MUL_GAS: u64 = 10;

/// Where [`call`] installs a contract: an address of 20 nonzero bytes, as a deployed one has about (the proof frame's
/// key, whose zero bytes cost 1 token and the others 4: a frame that pays its standard gas pays for them).
pub const VERIFIER: Address = Address::new([0x11; 20]);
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

/// The gas of `KECCAKF1600` (EIP-8563), besides its memory's expansion.
pub const KECCAKF1600_GAS: u64 = 60;

/// The bytes `KECCAKF1600` permutes: the 25 lanes of Keccak-f\[1600\].
const KECCAK_STATE_BYTES: usize = 200;

/// `KECCAKF1600` (EIP-8563, draft): pops `offset` and applies Keccak-f\[1600\] in place to `memory[offset ..
/// offset + 200]`, its 25 lanes little-endian (FIPS 202), for 60 gas and the memory's expansion; it halts out of gas,
/// memory unchanged, if the gas is short or `offset + 200` is past any memory gas could pay for.
fn keccakf1600<W: InterpreterTypes, H: ?Sized>(context: InstructionContext<'_, H, W>) {
    gas!(context.interpreter, KECCAKF1600_GAS);
    let Some([offset]) = context.interpreter.stack.popn() else {
        context.interpreter.halt(InstructionResult::StackUnderflow);
        return;
    };
    // An offset past 2^32 bytes asks memory no gas pays for (its expansion alone is above 2^50 gas): out of gas.
    let offset = match offset.as_limbs() {
        &[low, 0, 0, 0] if low < 1 << 32 => low as usize,
        _ => {
            context.interpreter.halt(InstructionResult::MemoryOOG);
            return;
        }
    };
    if !context.interpreter.resize_memory(offset, KECCAK_STATE_BYTES) {
        context.interpreter.halt(InstructionResult::MemoryOOG);
        return;
    }
    let mut lanes = [0u64; 25];
    {
        let bytes = context.interpreter.memory.slice_len(offset, KECCAK_STATE_BYTES);
        for (lane, chunk) in lanes.iter_mut().zip(bytes.chunks_exact(8)) {
            *lane = u64::from_le_bytes(chunk.try_into().expect("8 bytes"));
        }
    }
    primitives::hash::keccak_f(&mut lanes);
    let bytes: Vec<u8> = lanes.iter().flat_map(|lane| lane.to_le_bytes()).collect();
    context.interpreter.memory.set(offset, &bytes);
}

/// Bytes at the standard rate: 16 gas a nonzero byte, 4 a zero byte.
fn calldata_gas(data: &[u8]) -> u64 {
    data.iter().map(|&byte| if byte == 0 { 4 } else { 16 }).sum()
}

/// A legacy transaction's gas (a deployment): its base cost, then the larger of its calldata at
/// the standard rate plus `execution`, and of its calldata at EIP-7976's floor, 64 gas a byte.
pub fn transaction_gas(calldata: &[u8], execution: u64) -> u64 {
    21_000 + (calldata_gas(calldata) + execution).max(64 * calldata.len() as u64)
}

/// A leanPCS proof frame's PIOP contract `data[2..22]`, its input (the claim, then the transcript) and the statement,
/// or `None` if [`proof_start`] rejects the frame.
fn piop_call(data: &[u8]) -> Option<(Address, Vec<u8>, &[u8])> {
    let end = proof_start(data)?;
    let (statement, transcript) = data[end..].split_at(STATEMENT_BYTES);
    Some((
        Address::from_slice(&data[2..22]),
        [&data[..end], transcript].concat(),
        statement,
    ))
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
const PURE_HALTS: &[u8] = &[
    0x30, 0x31, 0x32, 0x33, 0x3a, 0x3b, 0x3c, 0x3f, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a,
    0x4b, 0x54, 0x5c, 0xaa, 0xb0, 0xb1, 0xb2, 0xb3, 0xb4, 0xf1, 0xf2, 0xf4, 0xfa, 0x55, 0x5d, 0xa0, 0xa1, 0xa2, 0xa3,
    0xa4, 0xf0, 0xf5, 0xff,
];

/// An instruction that halts exceptionally.
fn halt<W: InterpreterTypes, H: ?Sized>(context: InstructionContext<'_, H, W>) {
    context.interpreter.halt(InstructionResult::InvalidFEOpcode);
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
    /// The gas of its execution: the transaction's without its base cost and its calldata. A creation's includes its
    /// 32,000, its init code's 2 a word and its code's deposit, 200 a byte.
    pub execution: u64,
    /// Each instruction's gas, by program counter, of the code called.
    pub gas_by_pc: Vec<u64>,
}

/// Call `code`, installed at [`VERIFIER`] with storage `storage` (slot, word), with `calldata`, from [`CALLER`]; the
/// transaction starts cold (EIP-2929).
pub fn call(code: &[u8], storage: &[(u8, [u8; 32])], calldata: &[u8]) -> Outcome {
    let mut chain = Chain::default();
    chain.install(VERIFIER, code);
    for &(slot, word) in storage {
        chain.store(VERIFIER, slot, word);
    }
    chain.call(VERIFIER, calldata)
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

    /// Put `word` in storage slot `slot` of the account at `address`.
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

    /// Deploy `init_code` by a transaction from [`DEPLOYER`] (EIP-170's and EIP-3860's limits enforced): the address,
    /// unless the creation failed, and the transaction's outcome.
    pub fn deploy(&mut self, init_code: &[u8]) -> (Option<Address>, Outcome) {
        let (outcome, created) = self.run(DEPLOYER, TxKind::Create, init_code, U256::ZERO);
        (created, outcome)
    }

    /// Send `calldata` from [`CALLER`] to `to`, with no value, leaving the chain as it was.
    pub fn call(&self, to: Address, calldata: &[u8]) -> Outcome {
        self.clone().run(CALLER, TxKind::Call(to), calldata, U256::ZERO).0
    }

    /// Run a transaction from `from`, sending `value` wei, and keep what it changes; and the address of the contract
    /// it created, if any. Each transaction starts cold (EIP-2929): its first `SLOAD` of a slot costs 2,100.
    pub fn run(&mut self, from: Address, to: TxKind, data: &[u8], value: U256) -> (Outcome, Option<Address>) {
        self.execute(from, to, data, value, None)
    }

    /// EIP-8141's pure context (its "Pure Context"): run `piop`'s code on `input` with exactly `gas`, the
    /// instructions that read the call's context, other accounts, the chain, the block, the transaction or storage,
    /// and those `STATICCALL` forbids, halting exceptionally (`PURE_HALTS`; a `STATICCALL` halts too, even of a
    /// precompile: no PIOP here calls one). The outcome's `execution` is the code's gas, without a call's.
    pub fn execute_pure(&self, piop: Address, input: &[u8], gas: u64) -> Outcome {
        self.clone()
            .execute(CALLER, TxKind::Call(piop), input, U256::ZERO, Some(gas))
            .0
    }

    /// The EIP draft's `LEANPCS_VERIFIER` on a leanPCS proof frame's `data` ([`crate::frame`]) with the frame's gas
    /// `gas`: the draft's `proof_start`, the PIOP contract `piop = data[2..22]` (not a precompile nor the verifier, not
    /// empty nor delegated code) charged `COLD_ACCOUNT_ACCESS`, run in the pure context ([`Self::execute_pure`]) on
    /// the claim and the transcript (the statement left out) with the rest of the gas; it accepts iff the run succeeds
    /// and returns exactly the 40 bytes of the statement. The statement itself is the block's to prove
    /// ([`crate::frame::block_proves`]).
    pub fn leanpcs_verifier(&self, data: &[u8], gas: u64) -> Verification {
        let rejected = Verification {
            accepted: false,
            outcome: None,
        };
        let Some((piop, input, statement)) = piop_call(data) else {
            return rejected;
        };
        let code = self.code(piop);
        // The precompiles' addresses: `0x00..=0x11` and P256VERIFY's `0x100` (EIP-7951).
        let precompile =
            piop.0[..18] == [0; 18] && ((piop.0[18] == 0 && piop.0[19] <= 0x11) || piop.0[18..] == [0x01, 0x00]);
        let delegated = code.starts_with(&[0xef, 0x01, 0x00]);
        if precompile || piop == LEANPCS_VERIFIER || gas < COLD_ACCOUNT_ACCESS || code.is_empty() || delegated {
            return rejected;
        }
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
        let (piop, input, _) = piop_call(data)?;
        Some(COLD_ACCOUNT_ACCESS + self.execute_pure(piop, &input, 30_000_000).execution)
    }

    fn execute(
        &mut self,
        from: Address,
        to: TxKind,
        data: &[u8],
        value: U256,
        pure: Option<u64>,
    ) -> (Outcome, Option<Address>) {
        // Senders have funds for the value; gas is free.
        let nonce = self
            .db
            .cache
            .accounts
            .get(&from)
            .map_or(0, |account| account.info.nonce);
        let balance = U256::from(10u64.pow(18));
        self.db
            .insert_account_info(from, AccountInfo::from_balance(balance).with_nonce(nonce));
        let mut inspector = GasByPc::default();
        for (address, account) in &self.db.cache.accounts {
            let size = account
                .info
                .code
                .as_ref()
                .map_or(0, |code| code.original_byte_slice().len());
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
        // Cancun has no calldata floor, so the gas it reports separates into calldata and execution.
        let mut evm = Context::mainnet()
            .with_db(&mut self.db)
            .modify_cfg_chained(|cfg| cfg.spec = SpecId::CANCUN)
            .modify_block_chained(|block| block.gas_limit = u64::MAX)
            .build_mainnet_with_inspector(inspector);
        evm.instruction.insert_instruction(FIELD_MUL, field_mul);
        evm.instruction.insert_instruction(KECCAKF1600, keccakf1600);
        if pure.is_some() {
            for &op in PURE_HALTS {
                evm.instruction.insert_instruction(op, halt);
            }
        }
        let result = evm.inspect_tx_commit(tx).expect("a valid transaction");
        let mut inspector = std::mem::take(&mut evm.inspector);
        while !inspector.frames.is_empty() {
            inspector.finish();
        }
        let gas_by_pc = match to {
            TxKind::Call(to) => inspector
                .gas
                .into_iter()
                .find(|(address, _)| *address == to)
                .map(|(_, gas)| gas),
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
        };
        (outcome, created)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::op::{KECCAKF1600, MSTORE8, PUSH0, RETURN, push, push_usize};

    fn hex(text: &str) -> Vec<u8> {
        let text: String = text.split_whitespace().collect();
        (0..text.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
            .collect()
    }

    /// `KECCAKF1600` at `offset` after `setup`, then the first `out` bytes of memory returned; the instruction's gas.
    fn permute(setup: &[u8], offset: &[u8], out: usize) -> (Option<Vec<u8>>, u64) {
        let at = setup.len() + push(offset).len();
        let code = [setup, &push(offset), &[KECCAKF1600], &push_usize(out), &[PUSH0, RETURN]].concat();
        let outcome = call(&code, &[], &[]);
        let gas = outcome.gas_by_pc.get(at).copied().unwrap_or(0);
        (outcome.output, gas)
    }

    /// EIP-8563's vectors 1 and 2: the permutation, little-endian lanes, and its gas (60 and the memory's expansion).
    #[test]
    fn eip_8563_vectors() {
        let one = hex("e7dde140798f25f18a47c033f9ccd584eea95aa61e2698d54d49806f304715bd
             57d05362054e288bd46f8e7f2da497ffc44746a4a0e5fe90762e19d60cda5b8c
             9c05191bf7a630ad64fc8fd0b75a933035d617233fa95aeb0321710d26e6a6a9
             5f55cfdb167ca58126c84703cd31b8439f56a5111a2ff20161aed9215a63e505
             f270c98cf2febe641166c47b95703661cb0ed04f555a7cb8c832cf1c8ae83e8c
             14263aae22790c94e409c5a224f94118c26504e72635f5163ba1307fe944f675
             49a2ec5c7bfff1ea");
        assert_eq!(permute(&[], &[0], 200), (Some(one), 81));
        let two = hex("a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a
             5266beb7346bf3e26695ccca215987ff89bab376577bd9803b316afc55bdde28
             cc8ee4f1193dac03e934e4c1ec3a1978791ee8af23a987c2331f6001e34a6821
             5fe7099e467e2e28b8b682c2d21e7dd14e43afadd2e050f0b089a96afbf67553
             1ef1fa3260b9c6c2b2a155f0d34d6863b2c28e988b3908d926d30b3e90103f91
             1798474d6634fc3358de8f071a5c712b79973651927c0b145eebbdaaa7437385
             e5707bfb0e6e1392");
        // `B[0] = 0x06`, `B[135] = 0x80`: memory of 160 bytes before.
        let setup = [
            &push_usize(6)[..],
            &[PUSH0, MSTORE8],
            &push_usize(0x80),
            &push_usize(135),
            &[MSTORE8],
        ]
        .concat();
        assert_eq!(permute(&setup, &[0], 200), (Some(two), 66));
    }

    /// EIP-8563's edge cases: the memory's expansion at word boundaries and past memory already there, the bytes
    /// around the state unchanged, stack underflow, out of gas (memory unchanged), offsets past any memory.
    #[test]
    fn eip_8563_edge_cases() {
        assert_eq!(permute(&[], &[24], 0).1, 81);
        assert_eq!(permute(&[], &[25], 0).1, 84);
        // Memory of 704 bytes, then the state at 505: 736 bytes.
        let grown = [&push_usize(0)[..], &push_usize(703), &[MSTORE8]].concat();
        assert_eq!(permute(&grown, &505u16.to_be_bytes(), 0).1, 64);
        // `0xFF` at 0 .. 256, the state at 25: the bytes outside 25 .. 225 unchanged, those inside Keccak-f's.
        let ones: Vec<u8> = (0..256)
            .flat_map(|at| [&push_usize(0xff)[..], &push_usize(at), &[MSTORE8]].concat())
            .collect();
        let (out, _) = permute(&ones, &[25], 256);
        let out = out.expect("a run");
        assert!(out[..25].iter().chain(&out[225..]).all(|&byte| byte == 0xff));
        let mut lanes = [u64::MAX; 25];
        primitives::hash::keccak_f(&mut lanes);
        let expected: Vec<u8> = lanes.iter().flat_map(|lane| lane.to_le_bytes()).collect();
        assert_eq!(out[25..225], expected[..]);
        // Stack underflow.
        assert_eq!(call(&[KECCAKF1600], &[], &[]).output, None);
        // Offsets no memory reaches.
        for offset in [(1u128 << 64) - 200, 1 << 64] {
            assert_eq!(permute(&[], &offset.to_be_bytes(), 0).0, None);
        }
        for low in [231u8, 200, 1] {
            let mut offset = [0xffu8; 32];
            offset[31] = offset[31].wrapping_sub(low - 1);
            assert_eq!(permute(&[], &offset, 0).0, None);
        }
        // Out of gas: `PUSH0` (2) and the instruction's 81 at `offset = 0`; memory unchanged is unobservable after a
        // halt. In the pure context (allowed there, as in `STATICCALL`).
        let mut chain = Chain::default();
        chain.install(VERIFIER, &[PUSH0, KECCAKF1600]);
        assert!(chain.execute_pure(VERIFIER, &[], 83).output.is_some());
        assert!(chain.execute_pure(VERIFIER, &[], 82).output.is_none());
    }
}
