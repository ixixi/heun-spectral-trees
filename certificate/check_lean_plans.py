#!/usr/bin/env python3
"""Recreate the six Lean source trees and compare with a checkout.

Run python3 -B certificate/check_lean_plans.py from the repository root.
Pass --cpp to rebuild both C++17 search programs and check their proposed
trees too. All candidate data are untrusted inputs to the Lean proofs.
This consistency check itself has no role in the mathematical proof.
"""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import run, PIPE
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def check(actual, expected, label):
    if actual != expected:
        raise ValueError(f"mismatch in {label}")


def starts(filename):
    rows = [line.split() for line in (HERE / filename).read_text().splitlines()]
    return {int(row): int(first) for row, first in rows}


def candidates():
    first = starts("tight-start.txt")
    extra = starts("tight-extra-start.txt")
    check(sorted(first), [0, 1], "tight-start.txt")
    check(sorted(extra), [3, 4], "tight-extra-start.txt")
    return first | extra


def check_cpp(first):
    with TemporaryDirectory() as d:
        coefficients = (HERE / "coefficients.txt").read_bytes()
        for key in ("plan", "tight"):
            executable = Path(d) / key
            run(["g++", "-std=c++17", "-O2", str(HERE / f"suggest_{key}.cpp"),
                 "-o", str(executable)], check=True, cwd=ROOT)
            output = run([str(executable)], check=True, cwd=ROOT,
                         input=coefficients, stdout=PIPE).stdout
            if key == "plan":
                expected = b"".join((HERE / f"row{i}.plan").read_bytes() for i in range(6))
                check(output, expected, "row plans")
            else:
                check(output, (HERE / "tight.plan").read_bytes(), "tight.plan")
                extra = run([str(executable), "--extra", str(first[4])], check=True,
                            cwd=ROOT, input=coefficients, stdout=PIPE).stdout
                check(extra, (HERE / "tight-extra.plan").read_bytes(), "tight-extra.plan")


def generate(row, first=None):
    args = ["--row", str(row), "--batch", "all"]
    if first is None:
        packer = "pack_plan.py"
        plan = f"row{row}.plan"
        args.extend(["--limit", "400", "--chunk", "64"])
    else:
        packer = "pack_tight.py"
        plan = "tight.plan" if row < 2 else "tight-extra.plan"
        args.extend(["--start", str(first)])
    raw = run([sys.executable, "-B", str(HERE / packer), *args], cwd=ROOT,
              input=(HERE / plan).read_bytes(), stdout=PIPE, check=True).stdout
    files = {}
    chunks = raw.split(b"-- MODULE ")
    check(chunks[0], b"", packer)
    for chunk in chunks[1:]:
        title, _, source = chunk.partition(b"\n")
        name = title.decode("ascii") + ".lean"
        if name in files:
            raise ValueError(f"duplicate file {name}")
        files[name] = source
    return files


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--cpp", action="store_true", help="recompute the candidate trees")
    p.add_argument("--source", type=Path, default=ROOT / "HeunSpectralTrees" / "Finite",
                   help="directory containing the Lean proofs")
    args = p.parse_args()
    first = candidates()
    if args.cpp:
        check_cpp(first)
    for r in range(6):
        files = generate(r)
        parts = [f"Row{r}Part{i:03d}.lean" for i in range(len(files) - 1)]
        check(sorted(files), [f"Row{r}.lean", *parts], f"row {r} parts")
        start = first.get(r, len(parts))
        if r in first:
            new = generate(r, start)
            check(sorted(new), parts[start:], f"row {r} refined parts")
            files.update(new)
        found = sorted(p.name for p in args.source.glob(f"Row{r}*.lean"))
        check(found, sorted(files), f"row {r} filenames")
        for name, data in files.items():
            check((args.source / name).read_bytes(), data, name)
        print(f"row {r} matched {start} original and {len(parts)-start} refined parts and one join")


if __name__ == "__main__":
    main()
