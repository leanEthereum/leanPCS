// The cases of the pool test, for the Lean recording. The test file gives the trees, the runs and the edits of each
// cheating prover. `MERKLE_CASES` names a copy of `tests/merkle.rs` without its inner doc comment, which `pool.py`
// writes. Each case directory holds the inputs, the entries and the units that an edit leaves, the wiring and the
// witness of the Rust recording and its verdict.
#![allow(dead_code, unused_imports)]

include!(env!("MERKLE_CASES"));

use std::fmt::Write as _;
use std::fs;
use std::path::Path;

fn line<T: ToString>(label: &str, values: impl IntoIterator<Item = T>) -> String {
    let values: Vec<String> = values.into_iter().map(|v| v.to_string()).collect();
    format!("{label} {}\n", values.join(" "))
}

fn entry_lines(entries: &[Entry]) -> String {
    let mut text = line("entries", [entries.len()]);
    for entry in entries {
        let path = &entry.path;
        let mut words = vec![entry.slot as u64, u64::from(entry.repeat), path.leaf_index];
        words.extend([path.leaf.len(), path.siblings.len()].map(|n| n as u64));
        words.extend(path.leaf.iter().map(|k| k.0));
        words.extend(path.siblings.iter().flat_map(|s| Digest(*s).words()));
        text += &line("entry", words);
    }
    text
}

fn node_lines(nodes: &[Node]) -> String {
    let mut text = line("nodes", [nodes.len()]);
    for node in nodes {
        text += &line(
            "node",
            node.children
                .as_flattened()
                .iter()
                .copied()
                .chain([node.index, node.level]),
        );
    }
    text
}

/// The recording of `outcome`. It writes the inputs of each tree to `text` and, where the edit changes them, the
/// entries and the units that the opening takes.
fn recorded(run: &Run, edit: &Edit, text: &mut String) -> (Circuit, Vec<u64>, Vec<u64>) {
    *text += &line("active", [u8::from(run.active)]);
    let ((), circuit, witness) = record(|| {
        let active = booleans(&[run.active])[0];
        active.limbs()[0].public();
        let mut pool = Pool::default();
        for (number, (shape, opening)) in SHAPES.iter().zip(&run.openings).enumerate() {
            let mut t = Transcript::new(&opening.proof, [0; 32], [Word::constant(0); 4]);
            let mut height = OneHot::new(*shape.heights.start(), *shape.heights.end(), opening.height);
            height.value = opening.tree.height();
            let mut rows = OneHot::new(*shape.rows.start(), *shape.rows.end(), opening.row_words);
            rows.value = opening.tree.row_words;
            *text += &line(
                "tree",
                [
                    number,
                    *shape.heights.start(),
                    *shape.heights.end(),
                    opening.height,
                    height.value,
                    *shape.rows.start(),
                    *shape.rows.end(),
                    opening.row_words,
                    rows.value,
                    shape.leaf_words,
                ],
            );
            *text += &line("queries", &opening.queries);
            *text += &line("root", Digest(opening.root).words());
            *text += &line("proof", &opening.proof);
            let queries: Vec<Val> = opening.queries.iter().map(|&q| Val::free(E::new(q, 0, 0))).collect();
            let tree = merkle::Tree {
                number,
                root: Digest(opening.root).words().map(Word::free),
                height: &height,
                active: if number == 2 { active } else { Val::ONE },
            };
            let opened = t.switched(tree.active, vec![Val::ZERO; queries.len()], |t| {
                let mut entries = merkle::entries(t, &mut pool, &tree, &queries, rows.value, shape.leaf_words);
                let before = entry_lines(&entries) + &node_lines(&pool.nodes);
                edit(number, &mut entries, &mut pool.nodes);
                let after = entry_lines(&entries) + &node_lines(&pool.nodes);
                *text += &line("edited", [u8::from(before != after)]);
                if before != after {
                    *text += &after;
                }
                let fold = |row: &[Word]| {
                    Val::from_limbs([row[0], row[1], row[2]]) + row[3..].iter().map(|&w| Val::from(w)).sum::<Val>()
                };
                merkle::opening(&mut pool, &tree, &queries, &entries, &rows, shape.leaf_words, fold)
            });
            assert_eq!(t.finish(), Ok(()));
            let one_hots = height.entries.iter().chain(&rows.entries);
            let public = (one_hots.chain(&queries).chain(&opened).flat_map(|v| v.limbs())).chain(tree.root);
            public.for_each(Word::public);
        }
        pool.close(sizes());
    });
    let public: Vec<u64> = circuit.public.iter().map(|&cell| witness[cell as usize]).collect();
    (circuit, witness, public)
}

fn wiring(c: &Circuit) -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut word = |v: u64| bytes.extend(v.to_le_bytes());
    for g in &c.gates {
        for i in [g.a, g.b, g.c, g.d].into_iter().flatten() {
            word(i.into());
        }
    }
    for p in &c.permutations {
        for i in [p.input, p.output].into_iter().flatten() {
            word(i.into());
        }
    }
    for s in &c.shuffles {
        for &i in s.from.iter().chain(&s.to).flatten().flatten() {
            word(i.into());
        }
    }
    for &(i, v) in &c.constants {
        word(i.into());
        word(v);
    }
    for &i in &c.public {
        word(i.into());
    }
    bytes
}

/// Writes the inputs of one case, then the verdict, or `panics` where the recording panics.
fn write_case(dir: &Path, name: &str, run: &Run, edit: &Edit) {
    let folder = dir.join(name);
    fs::create_dir_all(&folder).expect("a case folder");
    let sizes = sizes();
    let mut text = line("sizes", [sizes.units, sizes.frees, sizes.sinks]);
    match catch_unwind(AssertUnwindSafe(|| recorded(run, edit, &mut text))) {
        Ok((circuit, witness, public)) => {
            let satisfied = circuit.check(&witness, &public).is_ok();
            text += &line("satisfied", [u8::from(satisfied)]);
            fs::write(folder.join("wiring"), wiring(&circuit)).expect("the wiring");
            let words: Vec<u8> = witness.iter().flat_map(|w| w.to_le_bytes()).collect();
            fs::write(folder.join("witness"), words).expect("the witness");
        }
        Err(_) => text += "panics\n",
    }
    fs::write(folder.join("case"), text).expect("the case");
}

fn main() {
    let dir = std::env::args().nth(1).expect("an output folder");
    let dir = Path::new(&dir);
    let trees: Vec<[NativeTree; 3]> = (CLASSES.iter())
        .map(|class| from_fn(|n| NativeTree::new(n, class.trees[n].0, class.trees[n].1, 0)))
        .collect();
    let runs: Vec<Run> = CLASSES
        .iter()
        .zip(&trees)
        .map(|(class, trees)| honest(class, trees))
        .collect();
    let mut names = String::new();
    let mut case = |name: String, run: &Run, edit: &Edit| {
        let folder = format!("case{}", names.lines().count());
        write_case(dir, &folder, run, edit);
        writeln!(names, "{folder} {name}").expect("a name");
    };
    for (k, run) in runs.iter().enumerate() {
        case(format!("class {k}"), run, &none());
    }
    case(
        "more units than the pool".into(),
        &runs[0],
        &on(2, |_, nodes| nodes.push(nodes[0])),
    );
    case(
        "a repeated entry with another row".into(),
        &runs[2],
        &on(0, |entries, _| last_word(first_repeat(entries))),
    );
    let (height, row_words, _) = CLASSES[2].trees[0];
    let prefixed = NativeTree::new(0, height, row_words, 1);
    for (name, run, edit) in cheats(&runs, &prefixed) {
        case(name.into(), &run, &edit);
    }
    fs::write(dir.join("list"), names).expect("the list");
}
