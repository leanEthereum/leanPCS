// Written by leanVM's `crates/tiers/generate.sh`; here without the CPU tiers' copies of the prover, which
// only leanVM's `scripts/tier-rustc` builds: `base` is the only tier.
tiers! {}

#[cfg(target_arch = "x86_64")]
const TABLE: &[(&str, &[&str])] = &[
    ("x86v4gfni", &["avx2", "bmi1", "bmi2", "fma", "lzcnt", "movbe", "f16c", "popcnt", "pclmulqdq", "avx512f", "avx512bw", "avx512cd", "avx512dq", "avx512vl", "vpclmulqdq", "gfni", "avx512vbmi"]),
    ("x86v3gfni", &["avx2", "bmi1", "bmi2", "fma", "lzcnt", "movbe", "f16c", "popcnt", "pclmulqdq", "vpclmulqdq", "gfni"]),
    ("x86v3clmul", &["avx2", "bmi1", "bmi2", "fma", "lzcnt", "movbe", "f16c", "popcnt", "pclmulqdq", "vpclmulqdq"]),
    ("x86v4", &["avx2", "bmi1", "bmi2", "fma", "lzcnt", "movbe", "f16c", "popcnt", "pclmulqdq", "avx512f", "avx512bw", "avx512cd", "avx512dq", "avx512vl"]),
    ("x86avx2", &["avx2", "pclmulqdq"]),
];

#[cfg(target_arch = "x86_64")]
const GATED: &[&str] = &["avx2", "pclmulqdq", "bmi2", "vpclmulqdq", "gfni", "avx512f", "avx512bw", "avx512vbmi"];

#[cfg(target_arch = "x86_64")]
fn on_cpu(feature: &str) -> bool {
    match feature {
        "avx2" => std::arch::is_x86_feature_detected!("avx2"),
        "bmi1" => std::arch::is_x86_feature_detected!("bmi1"),
        "bmi2" => std::arch::is_x86_feature_detected!("bmi2"),
        "fma" => std::arch::is_x86_feature_detected!("fma"),
        "lzcnt" => std::arch::is_x86_feature_detected!("lzcnt"),
        "movbe" => std::arch::is_x86_feature_detected!("movbe"),
        "f16c" => std::arch::is_x86_feature_detected!("f16c"),
        "popcnt" => std::arch::is_x86_feature_detected!("popcnt"),
        "pclmulqdq" => std::arch::is_x86_feature_detected!("pclmulqdq"),
        "avx512f" => std::arch::is_x86_feature_detected!("avx512f"),
        "avx512bw" => std::arch::is_x86_feature_detected!("avx512bw"),
        "avx512cd" => std::arch::is_x86_feature_detected!("avx512cd"),
        "avx512dq" => std::arch::is_x86_feature_detected!("avx512dq"),
        "avx512vl" => std::arch::is_x86_feature_detected!("avx512vl"),
        "vpclmulqdq" => std::arch::is_x86_feature_detected!("vpclmulqdq"),
        "gfni" => std::arch::is_x86_feature_detected!("gfni"),
        "avx512vbmi" => std::arch::is_x86_feature_detected!("avx512vbmi"),
        _ => false,
    }
}

#[cfg(target_arch = "x86_64")]
const IN_BUILD: &[(&str, bool)] = &[
    ("avx2", cfg!(target_feature = "avx2")),
    ("bmi1", cfg!(target_feature = "bmi1")),
    ("bmi2", cfg!(target_feature = "bmi2")),
    ("fma", cfg!(target_feature = "fma")),
    ("lzcnt", cfg!(target_feature = "lzcnt")),
    ("movbe", cfg!(target_feature = "movbe")),
    ("f16c", cfg!(target_feature = "f16c")),
    ("popcnt", cfg!(target_feature = "popcnt")),
    ("pclmulqdq", cfg!(target_feature = "pclmulqdq")),
    ("avx512f", cfg!(target_feature = "avx512f")),
    ("avx512bw", cfg!(target_feature = "avx512bw")),
    ("avx512cd", cfg!(target_feature = "avx512cd")),
    ("avx512dq", cfg!(target_feature = "avx512dq")),
    ("avx512vl", cfg!(target_feature = "avx512vl")),
    ("vpclmulqdq", cfg!(target_feature = "vpclmulqdq")),
    ("gfni", cfg!(target_feature = "gfni")),
    ("avx512vbmi", cfg!(target_feature = "avx512vbmi")),
];

#[cfg(target_arch = "aarch64")]
const TABLE: &[(&str, &[&str])] = &[
    ("armsha3", &["aes", "sha3"]),
    ("armaes", &["aes"]),
];

#[cfg(target_arch = "aarch64")]
const GATED: &[&str] = &["aes", "sha3"];

#[cfg(target_arch = "aarch64")]
fn on_cpu(feature: &str) -> bool {
    match feature {
        "aes" => std::arch::is_aarch64_feature_detected!("aes"),
        "sha3" => std::arch::is_aarch64_feature_detected!("sha3"),
        _ => false,
    }
}

#[cfg(target_arch = "aarch64")]
const IN_BUILD: &[(&str, bool)] = &[
    ("aes", cfg!(target_feature = "aes")),
    ("sha3", cfg!(target_feature = "sha3")),
];

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
const TABLE: &[(&str, &[&str])] = &[];

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
const GATED: &[&str] = &[];

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
fn on_cpu(_: &str) -> bool {
    false
}

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
const IN_BUILD: &[(&str, bool)] = &[];
