// Part of this repository; the deployment follows this repository's crates/membership/evm/src/quotient.rs (now in
// v5z.rs). MIT OR Apache-2.0; see AGENTS.md.
//! What a contract's call costs: its gas by phase ([`phases`]), on sample calldata ([`sample_stream`]).

/// One phase's share of a call.
#[derive(Clone, Debug)]
pub struct PhaseGas {
    pub phase: &'static str,
    pub gas: u64,
}

/// The gas of each phase: each instruction's (`gas_by_pc`) summed by the phase of its code (`phase_of`; `past` past
/// its end), in the order the phases first take gas.
pub fn phases(gas_by_pc: &[u64], phase_of: &[&'static str], past: &'static str) -> Vec<PhaseGas> {
    let mut phases: Vec<PhaseGas> = Vec::new();
    for (pc, &gas) in gas_by_pc.iter().enumerate().filter(|&(_, &gas)| gas > 0) {
        let phase = phase_of.get(pc).copied().unwrap_or(past);
        match phases.iter_mut().find(|p| p.phase == phase) {
            Some(p) => p.gas += gas,
            None => phases.push(PhaseGas { phase, gas }),
        }
    }
    phases
}

/// A stream of `len` bytes, pseudo-random as a proof's are (a contract's gas does not depend on them; the
/// transaction's does, on its zero bytes only).
pub fn sample_stream(len: usize, seed: u64) -> Vec<u8> {
    let mut state = seed | 1;
    (0..len)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state >> 24) as u8
        })
        .collect()
}
