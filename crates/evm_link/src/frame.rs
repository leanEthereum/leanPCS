// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The EIP draft's **leanPCS proof frame** (`eip-draft_leanPCS.md`, "The proof frame"; `docs/night/eipfaithful.md`):
//! an EIP-8141 proof frame whose verifier is `LEANPCS_VERIFIER`, its `data` a claim and a proof,
//!
//! ```text
//! key   = piop (20 bytes) || piop_key (12, 32 or 40 bytes; 12 zero bytes for none)
//! claim = k (1 byte) || m (1 byte) || key (k bytes) || msg (m bytes)        # 32 <= m <= 64
//! proof = statement (40 bytes) || transcript
//! data  = claim || proof
//! ```
//!
//! `LEANPCS_VERIFIER` runs the PIOP contract `piop` in EIP-8141's pure context on `claim || transcript` (the resolved
//! claim: an explicit `msg` here, so the claim as it is) with the frame's gas less `COLD_ACCOUNT_ACCESS`, and accepts
//! iff it returns exactly the 40 bytes of `statement` (`crate::machine::Chain::leanpcs_verifier`). The frame adds the
//! dependency `(LEANPCS_SCHEME, statement, PCS_VK_HASH)`, which the block proves: `statement` is
//! [`crate::wire::pcs_statement`] of claims each of which has an opening ([`block_proves`]). Gas: the frame's data
//! as EIP-8141 prices a proof frame's, its execution (its `limits.execution`), and `PCS_GAS` ([`proof_frame_gas`]).

use crate::wire::{H40_BYTES, MAX_PCS_CLAIMS_PER_STATEMENT, pcs_statement, well_formed};

/// The EIP draft's `LEANPCS_SCHEME`: a dependency record's scheme byte.
pub const LEANPCS_SCHEME: u8 = 0x12;

/// The EIP draft's `PCS_GAS`: what each leanPCS proof frame adds, whatever its number of claims.
pub const PCS_GAS: u64 = 5_000;

/// EIP-2929's cold account access, which `LEANPCS_VERIFIER` charges for the PIOP contract.
pub const COLD_ACCOUNT_ACCESS: u64 = 2_600;

/// The bytes of a PIOP contract's address, the key's first.
pub const PIOP_BYTES: usize = 20;

/// The key's lengths the draft allows: the address and a `piop_key` of 12 (zero bytes: none), 32 or 40 bytes.
pub const KEY_LENGTHS: [usize; 3] = [32, 52, 60];

/// The key of a PIOP contract that needs no `piop_key`: its address, then 12 zero bytes (`k = 32`).
pub fn empty_key(piop: &[u8; PIOP_BYTES]) -> [u8; 32] {
    let mut key = [0; 32];
    key[..PIOP_BYTES].copy_from_slice(piop);
    key
}

/// The bytes of a statement, the proof's first.
pub const STATEMENT_BYTES: usize = H40_BYTES;

/// A leanPCS claim: `k || m || key || msg`. Panics on lengths the draft does not allow (`k` of 32, 52 or 60 bytes,
/// `m` of 32 to 64).
pub fn claim(key: &[u8], msg: &[u8]) -> Vec<u8> {
    assert!(KEY_LENGTHS.contains(&key.len()), "a key of 32, 52 or 60 bytes");
    assert!((32..=64).contains(&msg.len()), "a message of 32 to 64 bytes");
    [&[key.len() as u8, msg.len() as u8][..], key, msg].concat()
}

/// A leanPCS proof frame's `data`: [`claim`]`(key, msg) || statement || transcript`.
pub fn proof_frame(key: &[u8], msg: &[u8], statement: &[u8; STATEMENT_BYTES], transcript: &[u8]) -> Vec<u8> {
    [&claim(key, msg)[..], statement, transcript].concat()
}

/// The draft's `proof_start(data)`: where the proof starts (the claim's length), or `None` where its assertion fails
/// (which invalidates the transaction): `k` one of 32, 52, 60, `32 <= m <= 64`, a nonzero key, and room for the
/// claim and the 40-byte statement.
pub fn proof_start(data: &[u8]) -> Option<usize> {
    let (&[k, m], _) = data.split_first_chunk::<2>()?;
    let (k, m) = (k as usize, m as usize);
    let end = 2 + k + m;
    let ok = KEY_LENGTHS.contains(&k)
        && (32..=64).contains(&m)
        && data.len() >= end + STATEMENT_BYTES
        && data[2..2 + k].iter().any(|&b| b != 0);
    ok.then_some(end)
}

/// The frame's statement, read without running the EVM: its dependency is `(LEANPCS_SCHEME, statement,
/// PCS_VK_HASH)`. `None` for a frame [`proof_start`] rejects.
pub fn statement(data: &[u8]) -> Option<[u8; STATEMENT_BYTES]> {
    let end = proof_start(data)?;
    data[end..end + STATEMENT_BYTES].try_into().ok()
}

/// The dependency record of a statement, as EIP-8288's dependencies are encoded under the draft: 31 zero bytes, the
/// scheme, the statement, the verification key hash (104 bytes).
pub fn dependency_record(statement: &[u8; STATEMENT_BYTES], pcs_vk_hash: &[u8; 32]) -> Vec<u8> {
    [&[0u8; 31][..], &[LEANPCS_SCHEME], statement, pcs_vk_hash].concat()
}

/// What the block's recursive STARK checks of a statement (the draft, "Proving statements"): `1 <= k <=
/// MAX_PCS_CLAIMS_PER_STATEMENT` claims, each well-formed and with a successful `pcs_verify` (`claim_verifies`, given
/// the claim's index and bytes: `crates/pcs_claim`'s `lean_pcs::verify` of its opening), and
/// `pcs_statement(claims) == statement`.
pub fn block_proves<C: AsRef<[u8]>>(
    statement: &[u8; STATEMENT_BYTES],
    claims: &[C],
    mut claim_verifies: impl FnMut(usize, &[u8]) -> bool,
) -> bool {
    (1..=MAX_PCS_CLAIMS_PER_STATEMENT).contains(&claims.len())
        && claims.iter().enumerate().all(|(i, c)| well_formed(c.as_ref()) && claim_verifies(i, c.as_ref()))
        && pcs_statement(claims) == *statement
}

/// A frame transaction's gas for some of its frames, without `FRAME_TX_INTRINSIC_COST` and the per-frame costs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameTxGas {
    /// The frames' data at the standard rate, their execution, their PCS gas.
    pub standard: u64,
    /// The frames' data at 64 gas a byte (EIP-7976's floor), their PCS gas.
    pub floor: u64,
    /// The larger: what the transaction pays.
    pub total: u64,
}

/// EIP-8141's tokens of a proof frame's `data`: the claim's at 1 a zero byte and 4 a nonzero byte, the proof's at 4 a
/// byte whatever its value (a proof is elided from the signature hash, so its cost is a function of its length).
pub fn proof_frame_tokens(data: &[u8]) -> u64 {
    let end = proof_start(data).unwrap_or(data.len());
    let claim: u64 = data[..end].iter().map(|&b| if b == 0 { 1 } else { 4 }).sum();
    claim + 4 * (data.len() - end) as u64
}

/// The gas of one leanPCS proof frame of `data` whose `limits.execution` is `execution` (`COLD_ACCOUNT_ACCESS` and
/// the PIOP's gas: a proof frame is charged its full limit): standard `4 · tokens + execution + PCS_GAS` (16 gas a
/// nonzero byte of the claim, 4 a zero byte, 16 a byte of the proof), floor `64 · len(data) + PCS_GAS` (EIP-7976),
/// the larger paid. `PCS_GAS` is EIP-8288's `dependency_proof_gas`, on both sides.
pub fn proof_frame_gas(data: &[u8], execution: u64) -> FrameTxGas {
    let standard = 4 * proof_frame_tokens(data) + execution + PCS_GAS;
    let floor = 64 * data.len() as u64 + PCS_GAS;
    FrameTxGas {
        standard,
        floor,
        total: standard.max(floor),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proof_start_is_the_drafts() {
        let key = empty_key(&[7u8; 20]);
        let data = proof_frame(&key, &[1; 64], &[9; 40], &[3; 5]);
        assert_eq!(proof_start(&data), Some(98));
        assert_eq!(statement(&data), Some([9; 40]));
        assert_eq!(proof_start(&data[..98 + 39]), None, "no room for the statement");
        assert_eq!(proof_start(&data[..98 + 40]), Some(98), "an empty transcript");
        let mut zero_key = data.clone();
        zero_key[2..22].fill(0);
        assert_eq!(proof_start(&zero_key), None);
        for (k, m) in [(20, 64), (21, 64), (32, 31), (32, 65), (0, 32)] {
            let mut other = data.clone();
            other[..2].copy_from_slice(&[k, m]);
            assert_eq!(proof_start(&other), None, "{k} {m}");
        }
        assert_eq!(proof_start(&[20]), None);
        // The claim's bytes at 16/4, the proof's at 16 whatever their value.
        let gas = proof_frame_gas(&[&claim(&key, &[0; 32])[..], &[0; 41]].concat(), 100);
        let claim_gas = 2 * 16 + 20 * 16 + 12 * 4 + 32 * 4;
        assert_eq!(gas.standard, claim_gas + 41 * 16 + 100 + PCS_GAS);
        assert_eq!(gas.floor, 64 * (66 + 41) + PCS_GAS);
        assert_eq!(dependency_record(&[1; 40], &[2; 32]).len(), 104);
    }
}
