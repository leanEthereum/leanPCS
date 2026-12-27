// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! OpenSSL 3.6.2's ML-DSA-87 key, message and signatures (`tests/vectors/openssl_mldsa87.txt`), as the circuit takes
//! them.

use crate::circuit::Witness;
use crate::mldsa::{ExpandedKey, PublicKey, Signature, message_prime, mu};

const TEXT: &str = include_str!("../tests/vectors/openssl_mldsa87.txt");

/// Bytes in lowercase hex.
pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Hex decoded.
pub fn unhex(hex: &str) -> Vec<u8> {
    (0..hex.len() / 2)
        .map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex"))
        .collect()
}

/// A field of the vector file, its hex decoded.
pub fn field(name: &str) -> Vec<u8> {
    let line = TEXT.lines().find(|l| l.starts_with(&format!("{name} = "))).expect(name);
    unhex(&line[name.len() + 3..])
}

/// The expanded key and the witnesses of the deterministic and the hedged signature, on the message's `μ` (empty
/// context).
pub fn openssl() -> (ExpandedKey, [Witness; 2]) {
    let pk = PublicKey::decode(&field("pk"));
    let key = ExpandedKey::of(&pk);
    let mu = mu(&pk.tr(), &message_prime(&field("msg"), b""));
    let w = ["sig_deterministic", "sig_hedged"]
        .map(|name| Witness::new(&key, &mu, &Signature::decode(&field(name)).unwrap()).expect("verifies"));
    (key, w)
}
