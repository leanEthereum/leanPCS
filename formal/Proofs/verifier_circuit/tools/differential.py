"""Compare the Lean and Rust circuits at a small class and at each class directory (--class) that
`crates/leanvm/rec/tests/lean_middle_data.rs` writes, each at the range of its class alone. Pass --box with two class
directories to compare the circuit at the box between the two classes, and --capacity with a class directory and a
stack log to compare the circuit at the range of that capacity, each with the program of the class directory. Pass --replay to
replay an honest proof of a fixture and its rejected cases, and --guest with a class directory and its prepared guest to
replay a proof of the guest."""

import argparse
import filecmp
import sys
import json
from pathlib import Path
import subprocess
import tempfile
import time

tools = Path(__file__).resolve().parent
package = tools.parent
repo = package.parents[2]


def run(args, cwd):
    result = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        result.check_returncode()
    return result.stdout


def compile_runner(command, source, binary, crates):
    output = run(command + ["--release", "--locked", "--offline", "-p",
                            "leanvm_verifier_circuit", "--message-format=json"], repo)
    libraries = {}
    paths = set()
    for line in output.splitlines():
        artifact = json.loads(line)
        if artifact["reason"] != "compiler-artifact":
            continue
        for name in artifact["filenames"]:
            path = Path(name)
            paths.add(path.parent)
            if path.suffix == ".rlib":
                libraries[artifact["target"]["name"]] = path
    args = ["rustc", "--edition=2024", "-O", str(tools / source), "-o", str(binary)]
    for alias, crate in crates.items():
        args += ["--extern", f"{alias}={libraries[crate]}"]
    for path in sorted(paths):
        args += ["-L", f"dependency={path}"]
    run(args, repo)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--class", dest="classes", action="append", default=[], type=Path)
    parser.add_argument("--box", dest="boxes", action="append", default=[], nargs=2, type=Path,
                        metavar=("LOW", "HIGH"))
    parser.add_argument("--capacity", dest="capacities", action="append", default=[], nargs=2,
                        metavar=("CLASS", "STACK_LOG"))
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--guest", dest="guests", action="append", default=[], nargs=2, type=Path,
                        metavar=("CLASS", "GUEST"))
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        crates = {"leanvm_verifier": "verifier", "leanvm_verifier_circuit": "leanvm_verifier_circuit",
                  "leanvm_middle": "leanvm_middle"}
        compile_runner(["cargo", "build"], "counts.rs", directory / "counts", crates)
        circuits = [("the small class", []), *[(cls.name, [cls.resolve()]) for cls in opts.classes],
                    *[(f"the box {low.name} to {high.name}", [low.resolve(), high.resolve()])
                      for low, high in opts.boxes],
                    *[(f"the capacity {log} with {Path(cls).name}", [Path(cls).resolve(), log])
                      for cls, log in opts.capacities]]
        differing = []
        for name, args in circuits:
            rust = run([directory / "counts", directory / "rust.wiring", *args], repo).strip()
            lean = run(["lake", "exe", "verifier-circuit-counts", directory / "lean.wiring", *args], package).strip()
            if lean != rust:
                print(f"{name}: Lean {lean!r}\nRust {rust!r}", file=sys.stderr, flush=True)
                differing.append(name)
            elif not filecmp.cmp(directory / "rust.wiring", directory / "lean.wiring", shallow=False):
                print(f"{name}: circuit wiring differs", file=sys.stderr, flush=True)
                differing.append(name)
            else:
                print(rust, flush=True)
                print(f"Circuit wiring agrees byte for byte at {name}.", flush=True)
        if differing:
            raise SystemExit(f"The Lean and the Rust differ at {', '.join(differing)}.")
        replays = ([("the fixture", [])] if opts.replay else []) + \
            [(cls.name, [cls.resolve(), guest.resolve()]) for cls, guest in opts.guests]
        if replays:
            crates = {key: key for key in ("lean_vm_core", "verifier", "primitives", "isa",
                                           "zkdsl_compiler", "leanvm_verifier_circuit")}
            crates["leanvm_verifier"] = "verifier"
            compile_runner(["cargo", "test", "--test", "rejects", "--no-run"], "replay.rs", directory / "replay", crates)
        for index, (name, args) in enumerate(replays):
            folder = directory / f"replay{index}"
            folder.mkdir()
            started = time.monotonic()
            run([directory / "replay", folder, *args], repo)
            rust = time.monotonic() - started
            print(run(["lake", "exe", "verifier-circuit-replay", folder], package).strip())
            lean = time.monotonic() - started - rust
            print(f"Replay agrees at {name}, Rust {rust:.0f} s, Lean {lean:.0f} s.", flush=True)


if __name__ == "__main__":
    main()
