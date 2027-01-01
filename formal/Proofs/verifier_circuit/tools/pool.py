"""Compare the Lean and Rust recordings of the Merkle pool on the cases of `tests/merkle.rs`, which are the honest
classes, the pool with no room, and each cheating prover. The circuit wiring, the witness and the verdict must agree,
and the Lean serializer must give the stock opening of each tree that a satisfied case has."""

import argparse
import os
from pathlib import Path
import tempfile

from differential import compile_runner, package, repo, run


def main():
    argparse.ArgumentParser(description=__doc__).parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        crates = {"leanvm_verifier": "verifier", "leanvm_verifier_circuit": "leanvm_verifier_circuit",
                  "leanvm_middle": "leanvm_middle", "fiat_shamir_prover": "fiat_shamir_prover"}
        test = (repo / "crates/leanvm/verifier_circuit/tests/merkle.rs").read_text().splitlines(keepends=True)
        cases_source = directory / "merkle_cases.rs"
        cases_source.write_text("".join(line for line in test if not line.startswith("//!")))
        os.environ["MERKLE_CASES"] = str(cases_source)
        compile_runner(["cargo", "test", "--test", "merkle", "--no-run"], "pool.rs", directory / "pool", crates)
        cases = directory / "cases"
        cases.mkdir()
        run([directory / "pool", cases], package)
        print(run(["lake", "exe", "verifier-circuit-pool", cases], package).strip(), flush=True)


if __name__ == "__main__":
    main()
