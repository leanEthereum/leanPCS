// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! ML-DSA-87 signature verification as a circuit of membership's gate, proven by v5p, membership's v5z protocol
//! without zero knowledge (`quotient::v5z::Variant::Plain`; `docs/mldsa.md`): a leanPCS proof frame of membership's
//! shape (362 bytes), its PIOP contract `evm::v5z::contract_with(Variant::Plain, …)`, three PCS claims.
//!
//! - [`mldsa`]: ML-DSA-87 (FIPS 204), the reference the witness comes from (tested against OpenSSL).
//! - [`gadgets`]: rows with their values (Keccak-f and SHAKE256 by `quotient::circuit::Gates`), bits, free cells,
//!   assertions, exponent integers.
//! - [`circuit`]: the verification circuit for one public key, and its witness.
//! - [`vectors`]: OpenSSL's key and signatures.

pub mod circuit;
pub mod gadgets;
pub mod mldsa;
pub mod vectors;
