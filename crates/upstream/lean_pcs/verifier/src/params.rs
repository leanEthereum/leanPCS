//! The shapes of leanPCS: for each number of variables and rate, the query count and the fold grind of each level of
//! the opening.

use verifier::{
    INITIAL_FOLDING_FACTOR, Ladder, MAX_LOG_INV_RATE, MIN_LOG_INV_RATE, RESIDUAL_MAX_LOG,
    RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR, WhirConfig,
};

/// leanPCS's ladder: leanVM's level 0 (`2^6` lanes) and residual, then the domain shrinks by `4` bits after level 0
/// (leanVM `3`) and every later level folds `5` variables (leanVM `4`), each later reduction `1` as leanVM's.
pub const LADDER: Ladder = Ladder::new(
    INITIAL_FOLDING_FACTOR,
    4,
    5,
    RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR,
    RESIDUAL_MAX_LOG,
);

/// Round-by-round target (bits): the error of every verifier message is at most `2^-SECURITY_BITS`, a ground
/// message's after its grind.
pub const SECURITY_BITS: u32 = 160;

/// The least number of variables `n`.
pub const MIN_VARIABLES: usize = 16;

/// The largest number of variables `n`.
pub const MAX_VARIABLES: usize = 32;

/// Query counts by rate exponent and number of variables, one for each level, pinned by `whir_table`.
#[rustfmt::skip]
const WHIR_QUERIES: [[&[usize]; MAX_VARIABLES - MIN_VARIABLES + 1]; MAX_LOG_INV_RATE - MIN_LOG_INV_RATE + 1] = [
    [&[345,94], &[345,95,36], &[345,95,39], &[345,96,40], &[345,96,41], &[345,96,41], &[345,96,41,24], &[345,96,41,26], &[345,96,41,26], &[345,96,41,26], &[345,96,41,26], &[345,96,41,26,18], &[345,96,41,27,19], &[345,96,41,27,19], &[345,96,41,27,20], &[345,96,41,27,20], &[345,96,42,27,20,15]],
    [&[211,71], &[211,72,32], &[211,72,34], &[211,72,35], &[211,72,36], &[211,72,36], &[211,72,36,22], &[211,72,36,24], &[211,72,36,24], &[211,72,36,24], &[211,72,36,24], &[211,72,36,24,17], &[211,72,36,24,18], &[211,72,36,24,18], &[211,72,36,24,18], &[211,72,36,24,18], &[211,72,36,24,19,14]],
    [&[173,57], &[173,57,29], &[173,58,31], &[173,58,32], &[173,58,32], &[173,58,32], &[173,58,32,21], &[173,58,32,22], &[173,58,32,22], &[173,58,32,22], &[173,58,32,22], &[173,58,32,23,16], &[173,58,32,23,17], &[173,58,32,23,17], &[173,58,32,23,17], &[173,58,32,23,18], &[173,58,33,23,18,16]],
    [&[157,48], &[157,48,26], &[157,48,28], &[157,48,29], &[157,48,29], &[157,48,29], &[157,48,29,20], &[157,48,29,20], &[157,48,29,21], &[157,48,29,21], &[157,48,29,21], &[157,48,29,21,16], &[157,48,29,21,16], &[157,48,29,21,16], &[157,48,29,21,17], &[157,49,29,21,17], &[157,49,29,21,17,19]],
];

/// The bits of the proof of work before each fold challenge of a level, by rate exponent and number of variables, one
/// for each level, pinned by `whir_table`, whose parameter search gives them.
#[rustfmt::skip]
const WHIR_FOLD_GRINDING: [[&[u32]; MAX_VARIABLES - MIN_VARIABLES + 1]; MAX_LOG_INV_RATE - MIN_LOG_INV_RATE + 1] = [
    [&[0,0], &[0,0,0], &[0,9,0], &[0,0,1], &[0,2,0], &[0,3,1], &[0,5,4,5], &[0,6,6,0], &[0,7,8,3], &[0,8,9,7], &[0,9,10,11], &[0,10,12,15,12], &[0,11,13,4,8], &[0,12,14,5,13], &[0,13,15,6,8], &[0,14,16,7,9], &[0,15,8,8,10,14]],
    [&[0,0], &[0,0,0], &[0,0,4], &[0,2,5], &[0,3,0], &[0,4,2], &[0,5,4,15], &[0,6,5,1], &[0,7,7,3], &[0,8,8,6], &[0,9,9,8], &[0,10,10,10,12], &[0,11,11,12,8], &[0,12,12,13,11], &[0,13,13,14,14], &[0,14,14,15,16], &[0,15,15,16,12,16]],
    [&[0,1], &[0,9,0], &[0,0,0], &[0,0,0], &[0,1,1], &[0,2,4], &[0,3,5,3], &[0,4,7,4], &[0,5,8,7], &[0,6,9,11], &[0,7,11,15], &[0,8,12,6,16], &[0,9,13,7,10], &[0,10,14,8,12], &[0,11,15,9,15], &[0,12,16,10,13], &[0,13,10,11,14,16]],
    [&[0,0], &[0,1,6], &[0,2,0], &[0,4,0], &[0,5,1], &[0,6,3], &[0,7,5,4], &[0,9,6,10], &[0,10,7,5], &[0,11,8,6], &[0,12,9,8], &[0,13,10,9,12], &[0,14,11,10,12], &[0,15,12,11,15], &[0,16,13,12,14], &[0,11,14,13,15], &[0,12,15,14,16,16]],
];

/// The opening of `2^n` words at the rate exponent `log_inv_rate`: [`LADDER`] with the tabulated query counts and fold
/// grinds. `None` for an unsupported shape, or a table without one query count and one fold grind a level.
pub fn config(n: usize, log_inv_rate: usize) -> Option<WhirConfig> {
    let (rate, size) = (
        log_inv_rate.checked_sub(MIN_LOG_INV_RATE)?,
        n.checked_sub(MIN_VARIABLES)?,
    );
    let (queries, fold_grinding_bits) = (WHIR_QUERIES.get(rate)?.get(size)?, WHIR_FOLD_GRINDING[rate][size]);
    WhirConfig::with_ladder(LADDER, n, log_inv_rate, queries, fold_grinding_bits.to_vec()).ok()
}
