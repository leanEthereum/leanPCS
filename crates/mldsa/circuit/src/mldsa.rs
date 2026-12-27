// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! ML-DSA-87 (FIPS 204): key generation, signing and verification, written from the standard, with the intermediate
//! values the circuit's witness needs ([`Trace`]) and the expanded public key it is built for ([`ExpandedKey`]).
//! Tested against OpenSSL 3.6's ML-DSA-87 (`tests/openssl.rs`).
//!
//! Not constant time: a reference for witnesses and tests, not a signer.

use sha3::digest::{ExtendableOutput, Update, XofReader as _};

pub const Q: i64 = 8_380_417;
pub const N: usize = 256;
pub const D: u32 = 13;
pub const TAU: usize = 60;
/// `λ/4`: the bytes of `c̃`.
pub const CTILDE_BYTES: usize = 64;
pub const GAMMA1: i64 = 1 << 19;
pub const GAMMA2: i64 = (Q - 1) / 32;
pub const K: usize = 8;
pub const L: usize = 7;
pub const ETA: i64 = 2;
pub const BETA: i64 = 120;
pub const OMEGA: usize = 75;
pub const PK_BYTES: usize = 32 + 32 * K * 10;
pub const SK_BYTES: usize = 32 + 32 + 64 + 32 * ((K + L) * 3 + D as usize * K);
pub const SIG_BYTES: usize = CTILDE_BYTES + L * 32 * 20 + OMEGA + K;
/// `ζ = 1753`, a primitive 512-th root of unity mod `q`.
pub const ZETA: i64 = 1753;

pub type Poly = [i64; N];

fn shake256(parts: &[&[u8]], out: &mut [u8]) {
    reader::<sha3::Shake256>(parts).read(out);
}

/// The XOF `H` (SHAKE128 or SHAKE256) of the concatenated `parts`, to read from.
pub fn reader<H: Default + Update + ExtendableOutput>(parts: &[&[u8]]) -> H::Reader {
    let mut h = H::default();
    parts.iter().for_each(|p| h.update(p));
    h.finalize_xof()
}

/// `ζ^brv8(m) mod q`, `m < 256`: the NTT's twiddles (FIPS 204, Appendix B).
pub fn zetas() -> &'static [i64; N] {
    static ZETAS: std::sync::LazyLock<[i64; N]> =
        std::sync::LazyLock::new(|| std::array::from_fn(|m| pow_mod(ZETA, (m as u8).reverse_bits().into())));
    &ZETAS
}

fn pow_mod(b: i64, mut e: u64) -> i64 {
    let (mut acc, mut b) = (1i64, b.rem_euclid(Q));
    while e > 0 {
        if e & 1 == 1 {
            acc = acc * b % Q;
        }
        b = b * b % Q;
        e >>= 1;
    }
    acc
}

/// The forward NTT (FIPS 204, Algorithm 41), coefficients in `[0, q)` in and out.
pub fn ntt(w: &Poly) -> Poly {
    let zetas = zetas();
    let mut w = *w;
    let (mut m, mut len) = (0, 128);
    while len >= 1 {
        let mut start = 0;
        while start < N {
            m += 1;
            let z = zetas[m];
            for j in start..start + len {
                let t = z * w[j + len] % Q;
                w[j + len] = (w[j] - t).rem_euclid(Q);
                w[j] = (w[j] + t) % Q;
            }
            start += 2 * len;
        }
        len /= 2;
    }
    w
}

/// The inverse NTT (FIPS 204, Algorithm 42).
pub fn intt(w: &Poly) -> Poly {
    let zetas = zetas();
    let mut w = *w;
    let (mut m, mut len) = (N, 1);
    while len < N {
        let mut start = 0;
        while start < N {
            m -= 1;
            let z = Q - zetas[m];
            for j in start..start + len {
                let t = w[j];
                w[j] = (t + w[j + len]) % Q;
                w[j + len] = (t - w[j + len]).rem_euclid(Q) * z % Q;
            }
            start += 2 * len;
        }
        len *= 2;
    }
    const F: i64 = 8_347_681;
    w.map(|x| x * F % Q)
}

fn pointwise(a: &Poly, b: &Poly) -> Poly {
    std::array::from_fn(|i| a[i] * b[i] % Q)
}

fn add(a: &Poly, b: &Poly) -> Poly {
    std::array::from_fn(|i| (a[i] + b[i]).rem_euclid(Q))
}

fn sub(a: &Poly, b: &Poly) -> Poly {
    std::array::from_fn(|i| (a[i] - b[i]).rem_euclid(Q))
}

/// `p`'s coefficients in `[0, q)`.
fn canonical(p: &Poly) -> Poly {
    p.map(|x| x.rem_euclid(Q))
}

/// `Σ_j a[j] ∘ v[j]` in the NTT domain: a row of `Â` times a vector.
fn row_dot(a: &[Poly; L], v: &[Poly; L]) -> Poly {
    a.iter().zip(v).fold([0; N], |acc, (a, v)| add(&acc, &pointwise(a, v)))
}

/// A polynomial of 20-bit coefficients `γ1 − x` (BitUnpack with `a = γ1 − 1`, `b = γ1`): `z`'s and `y`'s encoding.
fn unpack_gamma1(bytes: &[u8]) -> Poly {
    let v = unpack(bytes, 20, N);
    std::array::from_fn(|j| GAMMA1 - i64::from(v[j]))
}

/// `r mod± α`: the representative in `(−α/2, α/2]`.
fn mod_pm(r: i64, alpha: i64) -> i64 {
    let r = r.rem_euclid(alpha);
    if r > alpha / 2 { r - alpha } else { r }
}

/// RejNTTPoly (Algorithm 30): a polynomial in the NTT domain from SHAKE128.
fn rej_ntt_poly(seed: &[u8]) -> Poly {
    let mut xof = reader::<sha3::Shake128>(&[seed]);
    let mut a = [0i64; N];
    let mut j = 0;
    while j < N {
        let mut s = [0u8; 3];
        xof.read(&mut s);
        let z = (i64::from(s[2] & 127) << 16) | (i64::from(s[1]) << 8) | i64::from(s[0]);
        if z < Q {
            a[j] = z;
            j += 1;
        }
    }
    a
}

/// RejBoundedPoly (Algorithm 31), `η = 2`.
fn rej_bounded_poly(seed: &[u8]) -> Poly {
    let mut xof = reader::<sha3::Shake256>(&[seed]);
    let mut a = [0i64; N];
    let mut j = 0;
    let half = |b: u8| (b < 15).then(|| ETA - i64::from(b % 5));
    while j < N {
        let mut z = [0u8; 1];
        xof.read(&mut z);
        if let Some(v) = half(z[0] & 15) {
            a[j] = v;
            j += 1;
        }
        if j < N
            && let Some(v) = half(z[0] >> 4)
        {
            a[j] = v;
            j += 1;
        }
    }
    a
}

/// ExpandA (Algorithm 32): `Â[r][s]`, in the NTT domain.
fn expand_a(rho: &[u8; 32]) -> Vec<[Poly; L]> {
    (0..K)
        .map(|r| std::array::from_fn(|s| rej_ntt_poly(&[&rho[..], &[s as u8, r as u8]].concat())))
        .collect()
}

/// SampleInBall (Algorithm 29): the challenge `c` of `c̃`, and the bytes of `SHAKE256(c̃)` it read.
fn sample_in_ball_counted(ctilde: &[u8]) -> (Poly, usize) {
    let mut xof = reader::<sha3::Shake256>(&[ctilde]);
    let mut s = [0u8; 8];
    xof.read(&mut s);
    let signs = u64::from_le_bytes(s);
    let (mut c, mut read) = ([0i64; N], s.len());
    for i in N - TAU..N {
        let j = loop {
            let mut b = [0u8; 1];
            xof.read(&mut b);
            read += 1;
            if usize::from(b[0]) <= i {
                break usize::from(b[0]);
            }
        };
        c[i] = c[j];
        c[j] = if (signs >> (i + TAU - N)) & 1 == 1 { -1 } else { 1 };
    }
    (c, read)
}

/// SampleInBall (Algorithm 29): the challenge `c ∈ {−1, 0, 1}^256` of `c̃`, `τ` coefficients nonzero.
pub fn sample_in_ball(ctilde: &[u8]) -> Poly {
    sample_in_ball_counted(ctilde).0
}

/// The bytes of `SHAKE256(c̃)` SampleInBall reads (at least 68; the circuit reads 136, one block).
pub fn sample_in_ball_bytes(ctilde: &[u8]) -> usize {
    sample_in_ball_counted(ctilde).1
}

/// Decompose (Algorithm 36): `(r1, r0)`, `r` in `[0, q)`.
pub fn decompose(r: i64) -> (i64, i64) {
    let r = r.rem_euclid(Q);
    let r0 = mod_pm(r, 2 * GAMMA2);
    if r - r0 == Q - 1 {
        (0, r0 - 1)
    } else {
        ((r - r0) / (2 * GAMMA2), r0)
    }
}

fn high_bits(r: i64) -> i64 {
    decompose(r).0
}

fn low_bits(r: i64) -> i64 {
    decompose(r).1
}

/// UseHint (Algorithm 40).
pub fn use_hint(h: bool, r: i64) -> i64 {
    let (r1, r0) = decompose(r);
    match (h, r0 > 0) {
        (false, _) => r1,
        (true, true) => (r1 + 1).rem_euclid(16),
        (true, false) => (r1 - 1).rem_euclid(16),
    }
}

fn infinity_norm(p: &Poly) -> i64 {
    p.iter().map(|&x| mod_pm(x, Q).abs()).max().unwrap()
}

/// Bits of `values`, each `bits` wide, little-endian, packed into bytes little-endian.
fn pack(values: impl IntoIterator<Item = u32>, bits: usize, out: &mut Vec<u8>) {
    let (mut acc, mut n) = (0u64, 0);
    for v in values {
        acc |= u64::from(v) << n;
        n += bits;
        while n >= 8 {
            out.push(acc as u8);
            acc >>= 8;
            n -= 8;
        }
    }
    assert_eq!(n, 0);
}

fn unpack(bytes: &[u8], bits: usize, count: usize) -> Vec<u32> {
    (0..count)
        .map(|i| {
            (0..bits).fold(0u32, |acc, b| {
                let at = i * bits + b;
                acc | (u32::from((bytes[at / 8] >> (at % 8)) & 1) << b)
            })
        })
        .collect()
}

/// w1Encode (Algorithm 28): 4 bits a coefficient.
pub fn w1_encode(w1: &[Poly; K]) -> Vec<u8> {
    let mut out = Vec::with_capacity(K * 128);
    for p in w1 {
        pack(p.iter().map(|&x| x as u32), 4, &mut out);
    }
    out
}

/// A public key, decoded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicKey {
    pub rho: [u8; 32],
    pub t1: [Poly; K],
}

impl PublicKey {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = self.rho.to_vec();
        for p in &self.t1 {
            pack(p.iter().map(|&x| x as u32), 10, &mut out);
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Self {
        assert_eq!(bytes.len(), PK_BYTES);
        let rho = bytes[..32].try_into().unwrap();
        let t1 = std::array::from_fn(|i| {
            let v = unpack(&bytes[32 + 320 * i..32 + 320 * (i + 1)], 10, N);
            std::array::from_fn(|j| i64::from(v[j]))
        });
        Self { rho, t1 }
    }

    /// `tr = H(pk, 64)`.
    pub fn tr(&self) -> [u8; 64] {
        let mut tr = [0; 64];
        shake256(&[&self.encode()], &mut tr);
        tr
    }
}

/// A secret key, decoded.
#[derive(Clone, Debug)]
pub struct SecretKey {
    pub rho: [u8; 32],
    pub key: [u8; 32],
    pub tr: [u8; 64],
    pub s1: [Poly; L],
    pub s2: [Poly; K],
    pub t0: [Poly; K],
}

impl SecretKey {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = [&self.rho[..], &self.key[..], &self.tr[..]].concat();
        for p in self.s1.iter().chain(&self.s2) {
            pack(p.iter().map(|&x| (ETA - mod_pm(x, Q)) as u32), 3, &mut out);
        }
        for p in &self.t0 {
            pack(
                p.iter().map(|&x| ((1 << (D - 1)) - mod_pm(x, Q)) as u32),
                D as usize,
                &mut out,
            );
        }
        out
    }
}

/// KeyGen_internal (Algorithm 6) from the 32-byte seed `ξ`.
pub fn keygen(xi: &[u8; 32]) -> (PublicKey, SecretKey) {
    let mut seeds = [0u8; 128];
    shake256(&[xi, &[K as u8, L as u8]], &mut seeds);
    let rho: [u8; 32] = seeds[..32].try_into().unwrap();
    let rho_prime = &seeds[32..96];
    let key: [u8; 32] = seeds[96..].try_into().unwrap();
    let a = expand_a(&rho);
    let s1: [Poly; L] = std::array::from_fn(|r| rej_bounded_poly(&[rho_prime, &(r as u16).to_le_bytes()].concat()));
    let s2: [Poly; K] =
        std::array::from_fn(|r| rej_bounded_poly(&[rho_prime, &((r + L) as u16).to_le_bytes()].concat()));
    let s1_hat = s1.map(|p| ntt(&canonical(&p)));
    let mut t1 = [[0i64; N]; K];
    let mut t0 = [[0i64; N]; K];
    for i in 0..K {
        let t = add(&intt(&row_dot(&a[i], &s1_hat)), &canonical(&s2[i]));
        for n in 0..N {
            let r0 = mod_pm(t[n], 1 << D);
            t1[i][n] = (t[n] - r0) >> D;
            t0[i][n] = r0;
        }
    }
    let pk = PublicKey { rho, t1 };
    let tr = pk.tr();
    (
        pk,
        SecretKey {
            rho,
            key,
            tr,
            s1,
            s2,
            t0,
        },
    )
}

/// A signature, decoded: `c̃`, `z` (centred), the hint bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub ctilde: [u8; CTILDE_BYTES],
    pub z: [Poly; L],
    pub h: [[bool; N]; K],
}

impl Signature {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = self.ctilde.to_vec();
        for p in &self.z {
            pack(p.iter().map(|&x| (GAMMA1 - x) as u32), 20, &mut out);
        }
        let mut hint = vec![0u8; OMEGA + K];
        let mut index = 0;
        for i in 0..K {
            for j in 0..N {
                if self.h[i][j] {
                    hint[index] = j as u8;
                    index += 1;
                }
            }
            hint[OMEGA + i] = index as u8;
        }
        out.extend(hint);
        out
    }

    /// sigDecode (Algorithm 27) with HintBitUnpack's checks; `None` on a malformed hint.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != SIG_BYTES {
            return None;
        }
        let ctilde = bytes[..CTILDE_BYTES].try_into().unwrap();
        let z = std::array::from_fn(|i| {
            let at = CTILDE_BYTES + 640 * i;
            unpack_gamma1(&bytes[at..at + 640])
        });
        let y = &bytes[CTILDE_BYTES + 640 * L..];
        let mut h = [[false; N]; K];
        let mut index = 0usize;
        for (i, hi) in h.iter_mut().enumerate() {
            let end = usize::from(y[OMEGA + i]);
            if end < index || end > OMEGA {
                return None;
            }
            let first = index;
            while index < end {
                if index > first && y[index - 1] >= y[index] {
                    return None;
                }
                hi[usize::from(y[index])] = true;
                index += 1;
            }
        }
        if y[index..OMEGA].iter().any(|&b| b != 0) {
            return None;
        }
        Some(Self { ctilde, z, h })
    }
}

/// `M' = 0 ‖ |ctx| ‖ ctx ‖ M` (pure ML-DSA, FIPS 204 Algorithm 2).
pub fn message_prime(message: &[u8], ctx: &[u8]) -> Vec<u8> {
    assert!(ctx.len() < 256);
    [&[0u8, ctx.len() as u8][..], ctx, message].concat()
}

/// `μ = H(tr ‖ M', 64)`.
pub fn mu(tr: &[u8; 64], message_prime: &[u8]) -> [u8; 64] {
    let mut mu = [0; 64];
    shake256(&[tr, message_prime], &mut mu);
    mu
}

/// Sign_internal (Algorithm 7) with randomness `rnd` (zero: the deterministic variant).
pub fn sign_internal(sk: &SecretKey, message_prime: &[u8], rnd: &[u8; 32]) -> Signature {
    let a = expand_a(&sk.rho);
    let s1_hat = sk.s1.map(|p| ntt(&canonical(&p)));
    let s2_hat = sk.s2.map(|p| ntt(&canonical(&p)));
    let t0_hat = sk.t0.map(|p| ntt(&canonical(&p)));
    let mu = mu(&sk.tr, message_prime);
    let mut rho2 = [0u8; 64];
    shake256(&[&sk.key, rnd, &mu], &mut rho2);
    let mut kappa = 0u16;
    loop {
        let y: [Poly; L] = std::array::from_fn(|r| {
            let mut v = [0u8; 640];
            shake256(&[&rho2, &(kappa + r as u16).to_le_bytes()], &mut v);
            unpack_gamma1(&v)
        });
        kappa += L as u16;
        let y_hat = y.map(|p| ntt(&canonical(&p)));
        let w: [Poly; K] = std::array::from_fn(|i| intt(&row_dot(&a[i], &y_hat)));
        let w1 = w.map(|p| p.map(high_bits));
        let mut ctilde = [0u8; CTILDE_BYTES];
        shake256(&[&mu, &w1_encode(&w1)], &mut ctilde);
        let c = sample_in_ball(&ctilde);
        let c_hat = ntt(&canonical(&c));
        let cs1 = s1_hat.map(|p| intt(&pointwise(&c_hat, &p)));
        let cs2 = s2_hat.map(|p| intt(&pointwise(&c_hat, &p)));
        let z: [Poly; L] = std::array::from_fn(|j| add(&canonical(&y[j]), &cs1[j]).map(|x| mod_pm(x, Q)));
        let w_cs2: [Poly; K] = std::array::from_fn(|i| sub(&w[i], &cs2[i]));
        if z.iter().any(|p| infinity_norm(p) >= GAMMA1 - BETA)
            || w_cs2
                .iter()
                .any(|p| p.iter().any(|&x| low_bits(x).abs() >= GAMMA2 - BETA))
        {
            continue;
        }
        let ct0 = t0_hat.map(|p| intt(&pointwise(&c_hat, &p)));
        let mut h = [[false; N]; K];
        let mut ones = 0;
        for i in 0..K {
            for n in 0..N {
                let r = (w_cs2[i][n] + ct0[i][n]).rem_euclid(Q);
                // MakeHint(−ct0, w − cs2 + ct0): the high bits of r and of r − ct0 differ.
                h[i][n] = high_bits(r) != high_bits((r - ct0[i][n]).rem_euclid(Q));
                ones += usize::from(h[i][n]);
            }
        }
        if ct0.iter().any(|p| infinity_norm(p) >= GAMMA2) || ones > OMEGA {
            continue;
        }
        return Signature { ctilde, z, h };
    }
}

/// The public key as the circuit is built for it: `Â` and `t̂ = NTT(t1 · 2^d)`, in the NTT domain, in `[0, q)`.
#[derive(Clone, Debug)]
pub struct ExpandedKey {
    pub a_hat: Vec<[Poly; L]>,
    pub t_hat: [Poly; K],
}

impl ExpandedKey {
    pub fn of(pk: &PublicKey) -> Self {
        Self {
            a_hat: expand_a(&pk.rho),
            t_hat: pk.t1.map(|p| ntt(&p.map(|x| (x << D) % Q))),
        }
    }
}

/// What verification computes, kept for the witness: `c`, `w'_approx` (canonical, `[0, q)`), `w'1`.
#[derive(Clone, Debug)]
pub struct Trace {
    pub c: Poly,
    pub w: [Poly; K],
    pub w1: [Poly; K],
}

/// Verify_internal (Algorithm 8) on `μ` (external μ) and the expanded key: the trace if it accepts.
pub fn verify_mu(key: &ExpandedKey, mu: &[u8; 64], sig: &Signature) -> Option<Trace> {
    if sig.z.iter().any(|p| infinity_norm(p) >= GAMMA1 - BETA) || sig.h.iter().flatten().filter(|&&b| b).count() > OMEGA
    {
        return None;
    }
    let c = sample_in_ball(&sig.ctilde);
    let c_hat = ntt(&canonical(&c));
    let z_hat = sig.z.map(|p| ntt(&canonical(&p)));
    let w: [Poly; K] =
        std::array::from_fn(|i| intt(&sub(&row_dot(&key.a_hat[i], &z_hat), &pointwise(&c_hat, &key.t_hat[i]))));
    let w1: [Poly; K] = std::array::from_fn(|i| std::array::from_fn(|n| use_hint(sig.h[i][n], w[i][n])));
    let mut ctilde = [0u8; CTILDE_BYTES];
    shake256(&[mu, &w1_encode(&w1)], &mut ctilde);
    (ctilde == sig.ctilde).then_some(Trace { c, w, w1 })
}

/// Verify (Algorithm 3 with Algorithm 8): the public key's and signature's bytes, the message and context.
pub fn verify(pk_bytes: &[u8], message: &[u8], ctx: &[u8], sig_bytes: &[u8]) -> bool {
    let pk = PublicKey::decode(pk_bytes);
    let Some(sig) = Signature::decode(sig_bytes) else {
        return false;
    };
    let mu = mu(&pk.tr(), &message_prime(message, ctx));
    verify_mu(&ExpandedKey::of(&pk), &mu, &sig).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!((PK_BYTES, SK_BYTES, SIG_BYTES), (2592, 4896, 4627));
    }

    #[test]
    fn ntt_inverts() {
        let p: Poly = std::array::from_fn(|i| (i as i64 * 7919 + 13) % Q);
        assert_eq!(intt(&ntt(&p)), p);
    }

    #[test]
    fn sign_verify_roundtrip() {
        let (pk, sk) = keygen(&[7; 32]);
        assert_eq!(sk.encode().len(), SK_BYTES);
        let msg = b"leanPCS";
        let sig = sign_internal(&sk, &message_prime(msg, b""), &[0; 32]);
        let bytes = sig.encode();
        assert_eq!(Signature::decode(&bytes).unwrap(), sig);
        assert!(verify(&pk.encode(), msg, b"", &bytes));
        assert!(!verify(&pk.encode(), b"other", b"", &bytes));
    }
}
