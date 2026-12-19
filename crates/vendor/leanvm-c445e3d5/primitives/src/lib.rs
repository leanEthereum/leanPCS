// Vendored from leanVM (https://github.com/leanEthereum/leanVM), commit c445e3d51a5a85031df47240595698f3b24897bf, file crates/primitives/src/lib.rs.
// MIT OR Apache-2.0 (see LICENSE-MIT, LICENSE-APACHE and AGENTS.md at the repository root).
// Removed here, with their tests: `pretty_integer`, `pretty_f64` (the vendored `bench`'s, removed), `log2_ceil_usize`,
// `par_collect`, which nothing uses any more.
// Added here: `transcript`, leanPCS's prover transcript (leanVM `7ded2a60`'s `fiat_shamir_prover`) on this crate's
// field.
//! Shared primitives: field kernels, bit transposes, multilinear helpers, and
//! small integer utilities.

pub mod bits;
pub mod field;
pub mod hash;
pub mod multilinear;
pub mod stream;
pub mod transcript;


#[cfg(feature = "test-util")]
pub mod test_rng;

/// `log2` of a power of two (panics otherwise).
pub fn log2_strict_usize(n: usize) -> usize {
    assert!(n.is_power_of_two(), "not a power of two: {n}");
    n.trailing_zeros() as usize
}

/// A vector of `len` uninitialized elements, to be filled in place.
///
/// It skips the zero-fill, which would cost one more pass over memory.
///
/// # Safety
///
/// Every element must be written before it is read.
///
/// Only plain-data elements are allowed, so dropping an unwritten one runs no code:
///
/// ```compile_fail
/// unsafe { crate::uninit_vec::<String>(1) };
/// ```
#[must_use]
#[expect(clippy::uninit_vec, reason = "the caller writes every element before reading it")]
pub unsafe fn uninit_vec<T: Copy>(len: usize) -> Vec<T> {
    // Exactly `len` slots, so the vector never reallocates while it is filled.
    let mut v = Vec::with_capacity(len);

    // SAFETY: the capacity holds `len` elements, and the caller writes each one before reading it.
    unsafe { v.set_len(len) };
    v
}
