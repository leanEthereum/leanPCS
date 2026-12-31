// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
// Converts the benchmark compiler's operands and host hints to the stock ISA.
use isa::{CompiledProgram, Op, Program, RHint};
use leanvm_verifier::{E, K};
use legacy_fields::field::F192;
use legacy_vm::cpu::{
    DerefMode, Op as OldOp,
    hints::{BitsDest, RHint as OldHint},
};

pub type Witness = Vec<(String, Vec<Vec<E>>)>;

fn word(f: F192) -> E {
    E::new(f.c0, f.c1, f.c2)
}

fn op(op: OldOp) -> Op {
    match op {
        OldOp::Xor { a, b, c } => Op::Xor { a, b, c },
        OldOp::Mul { a, b, c } => Op::Mul { a, b, c },
        OldOp::Set { o, k } => Op::Set { o, k: word(k) },
        OldOp::Deref { o1, o2, o3, mode } => Op::Deref {
            o1,
            o2,
            o3,
            mode: match mode {
                DerefMode::Cell => isa::DerefMode::Cell,
                DerefMode::Pc => isa::DerefMode::Pc,
                DerefMode::Fp => isa::DerefMode::Fp,
            },
        },
        OldOp::Jump { oc, od, of } => Op::Jump { oc, od, of },
        OldOp::Sha3 {
            m,
            tail,
            cap,
            out,
            stock_inputs,
        } => {
            let (b8, zero_pair) = stock_inputs.expect("stock compiler operands");
            Op::Keccak {
                m,
                tail,
                b8,
                cap: cap + 1,
                out,
                x: [zero_pair; 2],
                flags: isa::KeccakFlags {
                    state: true,
                    ..Default::default()
                },
            }
        }
    }
}

fn dest(bits: BitsDest) -> isa::BitsDest {
    match bits {
        BitsDest::Stack(i) => isa::BitsDest::Stack(i),
        BitsDest::Heap(i) => isa::BitsDest::Heap(i),
    }
}

fn hint(hint: OldHint) -> RHint {
    match hint {
        OldHint::FrameAddress { offset } => RHint::FrameAddress { offset },
        OldHint::AllocFrames {
            ptr,
            size,
            end,
            start_inverse,
        } => RHint::AllocFrames {
            ptr,
            size,
            end,
            start_inverse: K(start_inverse.0),
            tail: size,
        },
        OldHint::Alloc { ptr, size } => RHint::Alloc { ptr, size },
        OldHint::AllocDyn { ptr, size } => RHint::AllocDyn { ptr, size },
        OldHint::WitnessStack { name, base, len } => RHint::WitnessStack { name, base, len },
        OldHint::WitnessHeap { name, ptr, lo, len } => RHint::WitnessHeap { name, ptr, lo, len },
        OldHint::Log2Ceil {
            bits,
            dst,
            nbits,
            floor,
        } => RHint::Log2Ceil {
            bits: dest(bits),
            dst,
            nbits,
            floor,
        },
        OldHint::BitDecompose { value, bits, nbits } => RHint::BitDecompose {
            value,
            bits: dest(bits),
            nbits,
        },
        OldHint::BitDecomposeExp { value, bits, nbits } => RHint::BitDecomposeExp {
            value,
            bits: dest(bits),
            nbits,
        },
        OldHint::FieldLimbs { value, base, len } => RHint::FieldLimbs { value, base, len },
        OldHint::Inverse { value, dst } => RHint::Inverse { value, dst },
        OldHint::Print { label, cell } => RHint::Print { label, cell },
    }
}

pub fn leaf(signers: std::ops::Range<usize>) -> (Program, Witness, [E; 2]) {
    let (old, input) = legacy_leaf::stock_fixture(signers);
    let program = CompiledProgram {
        prog: old.prog.into_iter().map(op).collect(),
        hints: old
            .hints
            .into_iter()
            .map(|(pc, hs)| (pc, hs.into_iter().map(hint).collect()))
            .collect(),
        main_frame: old.main_frame,
        fn_ranges: old.fn_ranges,
        src_lines: old.src_lines,
    };
    let witness = old
        .witness
        .into_iter()
        .map(|(name, entries)| {
            let entries = entries.into_iter().map(|e| e.into_iter().map(word).collect()).collect();
            (name, entries)
        })
        .collect();
    (program.into(), witness, input.map(word))
}
