// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The reference ML-DSA-87 (`mldsa_circuit::mldsa`) against OpenSSL 3.6.2's (`tests/vectors/openssl_mldsa87.txt`):
//! the same public key from the seed, the same deterministic signature, and both of OpenSSL's signatures accepted.

use mldsa_circuit::mldsa::{self, PublicKey, Signature, keygen, message_prime, sign_internal, verify};
use mldsa_circuit::vectors::field;

#[test]
fn matches_openssl() {
    let seed: [u8; 32] = field("seed").try_into().unwrap();
    let (msg, pk_bytes) = (field("msg"), field("pk"));
    let (pk, sk) = keygen(&seed);
    assert_eq!(pk.encode(), pk_bytes, "public key from the seed");
    assert_eq!(PublicKey::decode(&pk_bytes), pk);
    let det = field("sig_deterministic");
    assert_eq!(
        sign_internal(&sk, &message_prime(&msg, b""), &[0; 32]).encode(),
        det,
        "deterministic signature"
    );
    for sig in [det, field("sig_hedged")] {
        assert!(Signature::decode(&sig).is_some());
        assert!(verify(&pk_bytes, &msg, b"", &sig));
        let mut bad = sig.clone();
        bad[100] ^= 1;
        assert!(!verify(&pk_bytes, &msg, b"", &bad));
    }
    assert_eq!(mldsa::SIG_BYTES, field("sig_hedged").len());
}
