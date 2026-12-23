// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The inputs of `formal/`'s `lake exe pi1-prover-diff` (the Lean honest prover `Spec.Pi1.proveWith` against this
//! crate's, byte for byte): a real Keccak VM trace's witness, and every intermediate of its proof.
//!
//! `LEANVM_TRACE=<dir of one trace> LEAN_PI1_OUT=<dir>`, then
//! `cargo test --release -p leanvm_univariate --test lean_pi1_prover -- --ignored --nocapture`.
//!
//! It runs `prover::prove`'s phases again with the same functions (`src/prover/prove.rs` at `KECCAK_REC4`, `F`
//! committed here, no garbage, the codewords kept), writing what each phase leaves, then checks that its proof is
//! `prove`'s byte for byte. Words are little-endian `u64`; an `E` is its three limbs `c0, c1, c2`.
//!
//! - `meta.txt`: `log_mem`, `log_bytecode`, `rows` (six), `steps` (their sum), `public` (32 bytes, hex), `program_iv`,
//!   `setup_root` (40 bytes, hex), `setup_ood` (three limbs, hex), `stack c1|c2|setup VARS`, `offset NAME BYTES` (the
//!   stream's length after each phase), `challenges NAME …` (hex limbs `c0:c1:c2`), `quotient NAME COUNT`,
//!   `opening COMMITMENT VARS` then `claim HEX` and `proof HEX` lines.
//! - `memory.bin`: the memory, `2^log_mem` words of three limbs (the witness `Spec.KeccakVm.Witness.memory`).
//! - `bytecode.bin`: leanVM's stacked bytecode, word `instruction + 2^log_bytecode · slot`, 16 slots.
//! - `tables.bin`: the placed tables, table by table, column by column, `2^height` words each; `memory_final.bin`,
//!   `bytecode_final.bin`: the final counts.
//! - `qflock.bin`: Flock's packed witness `z` (`q_flock`'s values).
//! - `c1.bin`, `c2.bin`, `setup.bin`: the three stacks' words (`2^vars` each).
//! - `stream.bin`: the stream.

use std::fmt::Write as _;
use std::io::Write as _;

use leanvm_statement::field::E;
use leanvm_statement::layout::{Form, SEP_MEM, tables};
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_statement::transcript::{Checks, KeccakChannel, KeccakWriter, keccak_seed, statement_words};
use leanvm_univariate::KECCAK_REC4;
use leanvm_univariate::claims::{Column, Combined, Commitment};
use leanvm_univariate::contract::{NAME, contract_iv};
use leanvm_univariate::heap::Leaves;
use leanvm_univariate::prover::bus::{Bus, expected_root, heap_of};
use leanvm_univariate::prover::columns::{c1_polys, setup_polys};
use leanvm_univariate::prover::opening;
use leanvm_univariate::prover::poly::{eval_k, eval_limbs, novel_limbs, novel_limbs_many};
use leanvm_univariate::prover::prove::{Config, prove};
use leanvm_univariate::prover::quotients::{self, Quotient};
use leanvm_univariate::prover::stack::Stack;
use leanvm_univariate::prover::trace::Trace;
use leanvm_univariate::prover::weight::Weight;
use leanvm_univariate::stacks::StackLayout;
use leanvm_univariate::verifier::{
    bus_challenges, c1_columns, c2_columns, chunks, constraint_count, expand_ring, flush_difference, late_challenges,
    point_challenge, reduce_combined, sent_columns, table_leaf_count,
};
use primitives::field::{F64, F192};
use quotient::ntt::Fill;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn e_hex(x: E) -> String {
    format!("{:x}:{:x}:{:x}", x.c0, x.c1, x.c2)
}

fn write_words(path: &std::path::Path, words: &[F64]) {
    let mut out = std::io::BufWriter::new(std::fs::File::create(path).expect("a file"));
    for w in words {
        out.write_all(&w.0.to_le_bytes()).expect("written");
    }
}

/// `tuple`'s fingerprint needs a sent value (`prove.rs`'s `reads_unsent`).
fn reads_unsent(tuple: &[Form], sent: &[bool]) -> bool {
    tuple.iter().any(|form| {
        form.terms()
            .any(|(monomial, c)| *c != E::default() && monomial.iter().any(|&i| !sent[i]))
    })
}

#[test]
#[ignore]
fn write_lean_prover_inputs() {
    let (Ok(dir), Ok(out)) = (std::env::var("LEANVM_TRACE"), std::env::var("LEAN_PI1_OUT")) else {
        println!("LEANVM_TRACE and LEAN_PI1_OUT are not set: nothing to write");
        return;
    };
    let out = std::path::PathBuf::from(out);
    std::fs::create_dir_all(&out).expect("the output directory");
    pcs_claim::threads_from_env();
    parallel::init();
    let mut trace = Trace::load(std::path::Path::new(&dir)).expect("a trace");
    // The witness: the memory (limbs 0, 1, 2) and the stacked bytecode, before placement.
    {
        let n = 1usize << trace.log_memory;
        let mut words = Vec::with_capacity(3 * n);
        for i in 0..n {
            for k in 0..3 {
                words.push(trace.memory[k][i]);
            }
        }
        write_words(&out.join("memory.bin"), &words);
        write_words(&out.join("bytecode.bin"), &trace.bytecode);
    }
    trace.place();
    let flock = trace.keccak_flock();
    let variant = KECCAK_REC4;
    let shape = trace.shape();
    let public = trace.public_input();
    let mut meta = String::new();
    writeln!(meta, "log_mem {}", trace.log_memory).unwrap();
    writeln!(meta, "log_bytecode {}", trace.log_bytecode).unwrap();
    writeln!(meta, "rows {}", trace.rows.map(|r| r.to_string()).join(" ")).unwrap();
    writeln!(meta, "steps {}", trace.rows.iter().sum::<u64>()).unwrap();
    writeln!(meta, "public {}", hex(&public)).unwrap();
    writeln!(meta, "program_iv {}", hex(&PROGRAM_IV)).unwrap();
    {
        let mut words = Vec::new();
        for columns in &trace.tables {
            for column in columns {
                words.extend_from_slice(column);
            }
        }
        write_words(&out.join("tables.bin"), &words);
        write_words(&out.join("memory_final.bin"), &trace.memory[3]);
        write_words(&out.join("bytecode_final.bin"), &trace.bytecode_final);
        write_words(
            &out.join("qflock.bin"),
            &flock.z.iter().map(|&w| F64(w)).collect::<Vec<_>>(),
        );
    }

    // `prove.rs`, phase by phase.
    let c1 = c1_polys(&trace);
    let setup = setup_polys(&trace);
    let mut fills: Vec<(Column, usize, Fill)> = vec![(Column::Qflock, 0, Fill::Raw(&flock.z))];
    for (t, columns) in c1.tables.iter().enumerate() {
        for (c, column) in columns.iter().enumerate() {
            fills.push((Column::Table { table: t, column: c }, 0, Fill::Sums(&column.novel)));
        }
        fills.push((Column::Inverse(t), 0, Fill::Sums(&c1.inverses[t].novel)));
    }
    for (k, column) in c1.memory.iter().enumerate() {
        fills.push((Column::Memory(k), 0, Fill::Sums(&column.novel)));
    }
    fills.push((Column::BytecodeFinal, 0, Fill::Sums(&c1.bytecode_final.novel)));
    let mut stack1 = Stack::filled(StackLayout::new(&c1_columns(&shape)), &fills);
    drop(fills);
    write_words(&out.join("c1.bin"), &stack1.words);
    stack1.commit(true);
    let committed1 = stack1.committed();
    let mut stack_f = leanvm_univariate::prover::setup::f_stack(&shape, &setup);
    write_words(&out.join("setup.bin"), &stack_f.words);
    stack_f.commit(true);
    let committed_f = stack_f.committed();
    let roots = leanvm_univariate::contract::SetupRoots {
        f: committed_f.root,
        f_ood: committed_f.ood.into(),
    };
    writeln!(meta, "setup_root {}", hex(&roots.f)).unwrap();
    writeln!(meta, "setup_ood {}", e_hex(roots.f_ood)).unwrap();
    writeln!(meta, "stack c1 {}", stack1.layout.vars).unwrap();
    writeln!(meta, "stack setup {}", stack_f.layout.vars).unwrap();

    let seed = keccak_seed(&NAME, &contract_iv(&shape, variant, &PROGRAM_IV, &roots), &public);
    writeln!(meta, "seed {}", hex(&seed)).unwrap();
    let mut writer = KeccakWriter::new(seed);
    for &rows in &trace.rows {
        writer.send_integer(rows, 4);
    }
    writer.send_root(&committed1.root);
    writer.send(committed1.ood.into());
    writeln!(meta, "offset c1 {}", writer.stream.len()).unwrap();
    let (alphas, beta, gamma, eq_first) = bus_challenges(&mut writer);
    writeln!(
        meta,
        "challenges bus {} {} {} {}",
        e_hex(alphas[0]),
        e_hex(beta),
        e_hex(gamma),
        e_hex(eq_first)
    )
    .unwrap();
    let alphas: Vec<F192> = alphas.into_iter().map(F192::from).collect();
    let (beta, gamma) = (F192::from(beta), F192::from(gamma));
    {
        let log_n = leanvm_statement::layout::KECCAK_R1CS_LOG_SIZE + trace.heights[leanvm_statement::layout::OP_SHA3];
        let fl = leanvm_univariate::prover::flock::prove(&mut writer, flock.clone(), variant, log_n, Some(eq_first))
            .expect("Flock");
        writeln!(meta, "challenges flock_point {}", fl.point.iter().map(|&x| e_hex(x)).collect::<Vec<_>>().join(" "))
            .unwrap();
        writeln!(meta, "challenges flock_slices {}", fl.slices.iter().map(|&x| e_hex(x)).collect::<Vec<_>>().join(" "))
            .unwrap();
    }
    writeln!(meta, "offset flock {}", writer.stream.len()).unwrap();

    let bus = Bus::new(&alphas, beta);
    let layout = shape.heap();
    let heap_values = heap_of(&trace, &bus, &layout).expect("the heap");
    assert_eq!(heap_values[1], expected_root(&bus, trace.log_bytecode), "the bus balances");
    let heap_novel = novel_limbs(&heap_values);
    let blocks: Vec<(usize, Leaves, usize)> = layout
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| b.leaves != Leaves::Unused)
        .map(|(i, b)| (i, b.leaves, b.r))
        .collect();
    let r_novels: Vec<[Vec<F64>; 3]> = novel_limbs_many(
        &blocks
            .iter()
            .map(|&(i, _, r)| {
                let at = layout.blocks[i].position as usize;
                &heap_values[at..at + (1 << r)]
            })
            .collect::<Vec<_>>(),
    );
    {
        let mut words = Vec::with_capacity(3 * heap_values.len());
        for v in &heap_values {
            let e = E::from(*v);
            words.extend([F64(e.c0), F64(e.c1), F64(e.c2)]);
        }
        write_words(&out.join("heap.bin"), &words);
    }
    drop(heap_values);
    let tree = quotients::tree(&heap_novel);
    writeln!(meta, "quotient tree {}", tree.count).unwrap();
    let parts = quotients::constraint_parts(&trace, stack1.k(Column::Qflock), &c1, gamma);
    let mut jobs: Vec<Box<dyn quotients::Numerator + '_>> = Vec::new();
    for (&(_, kind, r), r_novel) in blocks.iter().zip(&r_novels) {
        if let Leaves::Table(t) = kind {
            let count = table_leaf_count(&tables()[t], r);
            jobs.push(quotients::table_leaf_numerator(&trace, t, &c1, &bus, r_novel, count));
        }
    }
    jobs.extend(parts.tables.iter().map(|p| p.numerator(&c1)));
    let mut batched = quotients::prefix_quotients(&jobs.iter().map(|j| &**j).collect::<Vec<_>>()).into_iter();
    drop(jobs);
    let mut leaf_quotients: Vec<(usize, Quotient)> = Vec::new();
    for (&(index, kind, r), r_novel) in blocks.iter().zip(&r_novels) {
        let n = 1u64 << r;
        let q = match kind {
            Leaves::Memory => quotients::memory_leaf(&trace, &c1, &setup, &bus, r_novel, n - 1),
            Leaves::Bytecode => quotients::bytecode_leaf(&trace, &c1, &setup, &bus, r_novel, n - 1),
            Leaves::Table(_) => batched.next().expect("a table's leaf"),
            Leaves::Unused => unreachable!(),
        };
        writeln!(meta, "quotient leaf_{index} {}", q.count).unwrap();
        leaf_quotients.push((index, q));
    }
    drop(r_novels);
    let r_w = shape.constraint_vars();
    let lines = {
        let [a, b] = trace.public;
        [(F64(a[0]), F64(b[0])), (F64(a[1]), F64(b[1])), (F64::ZERO, F64::ZERO)]
    };
    let mut constraint_parts: Vec<Quotient> = batched.collect();
    constraint_parts.push(quotients::public_part(&trace, &c1, parts.publics, lines));
    let constraint = quotients::sum_parts(constraint_parts, constraint_count(&shape));
    writeln!(meta, "quotient constraint {}", constraint.count).unwrap();
    let table_vars: Vec<Vec<usize>> = c1.tables.iter().map(|t| t.iter().map(|c| c.vars()).collect()).collect();
    drop(c1);

    let constraint_sizes = chunks(constraint.count);
    let leaf_sizes: Vec<(usize, Vec<usize>)> = leaf_quotients.iter().map(|(b, q)| (*b, chunks(q.count))).collect();
    let mut stack2 = {
        let mut fills: Vec<(Column, usize, Fill)> = Vec::new();
        for (limb, novel) in heap_novel.iter().enumerate() {
            fills.push((Column::Heap, limb, Fill::Sums(novel)));
        }
        let tree_sizes = [layout.h, 0];
        type ColumnOf<'a> = Box<dyn Fn(usize) -> Column + 'a>;
        let mut all: Vec<(&Quotient, &[usize], ColumnOf)> = vec![
            (&tree, &tree_sizes[..], Box::new(Column::TreeQuotient)),
            (&constraint, &constraint_sizes[..], Box::new(Column::ConstraintQuotient)),
        ];
        for ((block, q), (_, sizes)) in leaf_quotients.iter().zip(&leaf_sizes) {
            all.push((q, sizes, Box::new(move |chunk| Column::LeafQuotient { block: *block, chunk })));
        }
        for (q, sizes, column) in &all {
            for chunk in 0..sizes.len() {
                for limb in 0..3 {
                    fills.push((column(chunk), limb, Fill::Sums(q.chunk_novel(sizes, chunk, limb))));
                }
            }
        }
        Stack::filled(StackLayout::new(&c2_columns(layout.h, &constraint_sizes, &leaf_sizes)), &fills)
    };
    drop((heap_novel, tree, constraint, leaf_quotients));
    write_words(&out.join("c2.bin"), &stack2.words);
    writeln!(meta, "stack c2 {}", stack2.layout.vars).unwrap();
    stack2.commit(true);
    let committed2 = stack2.committed();
    writer.send_root(&committed2.root);
    writer.send(committed2.ood.into());
    writeln!(meta, "offset c2 {}", writer.stream.len()).unwrap();

    let (t_e, map) = point_challenge(&mut writer);
    writeln!(
        meta,
        "challenges point {} {}",
        e_hex(t_e),
        map.iter().map(|&x| e_hex(x)).collect::<Vec<_>>().join(" ")
    )
    .unwrap();
    let t = F192::from(t_e);
    let digit_count = layout.h.max(r_w + 4) + 2;
    let w: Vec<F192> = std::iter::successors(Some(t), |&x| Some(x * x + x))
        .take(digit_count)
        .collect();
    let mut sent_values: Vec<F192> = Vec::new();
    let weights = &bus.weights;
    for table in tables() {
        let tvars = &table_vars[table.opcode];
        let b = |c: usize| {
            stack1.k(Column::Table {
                table: table.opcode,
                column: c,
            })
        };
        let at: Vec<F192> =
            parallel::map_collect(tvars.len(), |c| primitives::multilinear::mle_eval(b(c), &w[..tvars[c]]));
        let mut sent = vec![false; table.width()];
        for c in sent_columns(&table) {
            sent_values.push(at[c]);
            sent[c] = true;
        }
        for (pulled, pushed) in table.flushes.pull.iter().zip(&table.flushes.push) {
            let fp = |tuple: &[Form]| {
                leanvm_univariate::prover::fingerprint::Fingerprint::new(tuple, weights, beta).at_e(|c| at[c])
            };
            if reads_unsent(pulled, &sent) {
                sent_values.push(fp(pulled));
            }
            if reads_unsent(&flush_difference(pushed, pulled), &sent) {
                sent_values.push(fp(pushed));
            }
        }
    }
    let lm = trace.log_memory;
    let lb = trace.log_bytecode;
    let mem_at: Vec<F192> = (0..4).map(|k| eval_k(stack1.k(Column::Memory(k)), &w[..lm])).collect();
    let address_at = eval_k(&setup.address.b, &w[..lm]);
    let memory_pull = beta
        + weights[0] * F192::from(SEP_MEM)
        + weights[1] * address_at
        + weights[2] * mem_at[3]
        + (0..3).fold(F192::ZERO, |acc, k| acc + weights[3 + k] * mem_at[k]);
    sent_values.extend([mem_at[3], address_at, memory_pull]);
    let bytecode_final_at = eval_k(stack1.k(Column::BytecodeFinal), &w[..lb]);
    let slots_at: Vec<F192> = setup.slots.iter().map(|s| eval_k(&s.b, &w[..lb])).collect();
    let bytecode_pull = beta
        + weights[2] * bytecode_final_at
        + (0..16)
            .filter(|&s| s != 2)
            .fold(F192::ZERO, |acc, s| acc + weights[s] * slots_at[s]);
    sent_values.extend([bytecode_final_at, bytecode_pull]);
    let heap_at = eval_limbs(stack2.limbs(Column::Heap), &w);
    let constraint_at = {
        let mut factor = F192::ONE;
        let mut sum = F192::ZERO;
        for (c, &e) in constraint_sizes.iter().enumerate() {
            sum += factor * eval_limbs(stack2.limbs(Column::ConstraintQuotient(c)), &w);
            factor *= w[e];
        }
        sum
    };
    sent_values.extend([heap_at, constraint_at]);
    for &v in &sent_values {
        writer.send(v.into());
    }
    writeln!(meta, "offset values {}", writer.stream.len()).unwrap();
    drop(setup);

    let (rho, lambda, f45) = late_challenges(&mut writer);
    writeln!(
        meta,
        "challenges late {} {} {} {}",
        e_hex(rho),
        e_hex(lambda),
        e_hex(f45[0]),
        e_hex(f45[1])
    )
    .unwrap();
    let lambda = F192::from(lambda);
    let combined: Vec<(Commitment, Combined<E>)> = {
        let mut channel = KeccakChannel::new(seed, &writer.stream, Checks::collect());
        let c = reduce_combined(&shape, statement_words(&public), &mut channel, variant).expect("reduce_combined");
        channel.finish().expect("the stream so far");
        assert!(channel.checks.hold(), "the verifier's checks on the stream so far");
        c.combined
            .iter()
            .map(|(commitment, claim)| (*commitment, expand_ring(claim, &c.ring_map)))
            .collect()
    };
    for (c, claim) in &combined {
        writeln!(meta, "combined {c:?} {} {}", claim.relations, e_hex(claim.value)).unwrap();
    }
    let stacks_of = |c: Commitment| -> &Stack {
        match c {
            Commitment::C1 => &stack1,
            Commitment::C2 => &stack2,
            Commitment::Setup => &stack_f,
        }
    };
    let batch_weights: Vec<Weight> = combined
        .iter()
        .map(|(c, claim)| {
            Weight::new(
                claim,
                &stacks_of(*c).layout,
                leanvm_univariate::verifier::QFLOCK_ROW_BITS,
            )
        })
        .collect();
    let stacks: Vec<(&[F64], usize)> = combined
        .iter()
        .map(|(c, _)| {
            let s = stacks_of(*c);
            (&s.words[..], s.layout.vars)
        })
        .collect();
    let target: F192 = combined
        .iter()
        .rev()
        .fold(F192::ZERO, |acc, (_, claim)| acc * lambda + F192::from(claim.value));
    let (point, values) =
        leanvm_univariate::prover::batch::prove_pairs(&mut writer, &stacks, batch_weights, lambda, target)
            .expect("the batch");
    writeln!(
        meta,
        "challenges batch {}",
        point.iter().map(|&x| e_hex(x.into())).collect::<Vec<_>>().join(" ")
    )
    .unwrap();
    writeln!(meta, "offset batch {}", writer.stream.len()).unwrap();
    std::fs::write(out.join("stream.bin"), &writer.stream).expect("the stream");

    let mut openings = Vec::new();
    for ((c, _), &value) in combined.iter().zip(&values) {
        let committed = stacks_of(*c).committed();
        let p = point[..committed.n].to_vec();
        let proof = opening::open(committed, &p, value);
        let claim = committed.claim(p, value);
        writeln!(meta, "opening {c:?} {}", committed.n).unwrap();
        writeln!(meta, "claim {}", hex(&claim.encode())).unwrap();
        writeln!(meta, "proof {}", hex(&proof)).unwrap();
        openings.push(proof);
    }
    std::fs::write(out.join("meta.txt"), &meta).expect("meta.txt");

    // The phases above are `prove`'s: the same proof, byte for byte.
    let config = Config {
        variant,
        low_memory: false,
        check: false,
        garbage: false,
        roots,
    };
    let (proof, _) = prove(&trace, flock, &PROGRAM_IV, config).expect("a proof");
    assert_eq!(proof.stream, writer.stream, "the stream is prove's");
    assert_eq!(proof.openings.len(), openings.len());
    for (theirs, mine) in proof.openings.iter().zip(&openings) {
        assert_eq!(&theirs.proof, mine, "an opening is prove's");
    }
    println!(
        "wrote {}: stream {} bytes, openings {:?} bytes",
        out.display(),
        writer.stream.len(),
        openings.iter().map(|o| o.len()).collect::<Vec<_>>()
    );
}
