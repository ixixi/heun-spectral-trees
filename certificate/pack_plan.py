#!/usr/bin/env python3
"""Emit a Lean proof script for one suggested tree or subtree on stdout.

Compile suggest_plan.cpp and feed its output on standard input. Coordinates
and subdivision directions are untrusted. The emitted theorem names its
actual initial box, and all arithmetical tests use kernel reduction.
"""
from argparse import ArgumentParser
from pathlib import Path
import sys


def parse_tree(text):
    chars = iter(text)

    def read():
        token = next(chars)
        if token == "x":
            return None
        if token not in "0123":
            raise ValueError("invalid axis")
        return int(token), read(), read()

    root = read()
    if next(chars, None) is not None:
        raise ValueError("unread data after tree")
    return root


def pack(tree):
    if tree is None:
        return 1, 1, 1, 1
    axis, upper, lower = tree
    a, na, ha, la = pack(upper)
    b, nb, hb, lb = pack(lower)
    return (axis << 1) | (a << 3) | (b << (na + 3)), 3 + na + nb, 1 + max(ha, hb), la + lb


def root_box(row, sample):
    scale = 10**9
    coeff = Path(__file__).with_name("coefficients.txt").read_text().splitlines()
    first = int(coeff[row].split()[0])
    end = 400000000 if sample else ((first + 1) * scale + first - 1) // first
    return [(0, end)] + [(0, scale)] * 3


def child(box, axis, direction):
    x = box.copy()
    lo, hi = x[axis]
    mid = (lo + hi) // 2
    x[axis] = (mid, hi) if direction == "U" else (lo, mid)
    return x


def lean_box(box):
    return "⟨" + ",".join(f"⟨{lo},{hi}⟩" for lo, hi in box) + "⟩"


def groups(node, box, path, limit):
    if pack(node)[3] <= limit:
        yield path, node, box
        return
    axis, upper, lower = node
    yield from groups(upper, child(box, axis, "U"), path+"U", limit)
    yield from groups(lower, child(box, axis, "L"), path+"L", limit)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--row", type=int, choices=range(6), required=True)
    parser.add_argument("--sample", action="store_true")
    parser.add_argument("--path", default="", help="sequence of U and L from the root")
    parser.add_argument("--list", type=int, metavar="MAX_LEAVES")
    parser.add_argument("--chunk", type=int, metavar="MAX_LEAVES", default=32,
                        help="maximum leaves per kernel reduction")
    parser.add_argument("--batch", help="batch number, 'count', 'join', or 'all'")
    parser.add_argument("--limit", type=int, default=400, help="maximum leaves in one batch")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("batch limit must be positive")
    if args.batch and (args.path or args.sample or args.list is not None):
        parser.error("batch processing starts at the original root")
    if args.chunk < 1:
        parser.error("MAX_LEAVES must be positive")
    if args.sample and args.row != 5:
        parser.error("the sample belongs to row 5")
    records = {int(i): (int(depth), plan)
               for i, depth, plan in (line.split() for line in sys.stdin)}
    depth, text = records[args.row]
    node = parse_tree(text)
    if pack(node)[2] != depth+1:
        raise ValueError("depth mismatch")
    box = root_box(args.row, args.sample)
    for direction in args.path:
        if node is None or direction not in "UL":
            parser.error("invalid path")
        box = child(box, node[0], direction)
        node = node[1 if direction == "U" else 2]
    if args.list is not None:
        if args.list < 1:
            parser.error("MAX_LEAVES must be positive")
        for path, sub, subbox in groups(node, box, args.path, args.list):
            _, nbits, h, leaves = pack(sub)
            print(path, leaves, nbits, h, lean_box(subbox))
        return
    batches = []
    boundary = set()
    if args.batch:
        size = 0
        for path, sub, subbox in groups(node, box, "", args.limit):
            leaves = pack(sub)[3]
            if not batches or leaves + size > args.limit:
                batches.append([])
                size = 0
            batches[-1].append((sub, subbox, path))
            boundary.add(path)
            size += leaves
        if args.batch == "count":
            print(len(batches))
            return
    def output(batch):
        print("module\n")
        if batch == "join":
            for j in range(len(batches)):
                print(f"public import HeunSpectralTrees.Finite.Row{args.row}Part{j:03d}")
        else:
            print("public import HeunSpectralTrees.Finite.BoxPlan")
        print("\n@[expose] public section\n\nnamespace HeunSpectralTrees.Finite.High.Generated\n")

        def emit(tree, coords, path):
            name = f"row{args.row}_" + ("sample_" if args.sample else "") + (path or "root")
            if batch == "join" and path in boundary:
                return name
            bits, _, fuel, leaves = pack(tree)
            if batch == "join":
                leaves = args.chunk + 1
            if leaves > args.chunk:
                axis, upper, lower = tree
                hu = emit(upper, child(coords, axis, "U"), path + "U")
                hl = emit(lower, child(coords, axis, "L"), path + "L")
            target = lean_box(coords) if args.sample or path else f"(constants {args.row}).initial"
            print("set_option maxHeartbeats 20000000 in")
            print(f"theorem {name} : Verified {args.row} {target} := by")
            if not path and not args.sample:
                print(f"  rw [show (constants {args.row}).initial = {lean_box(coords)} by decide +kernel]")
            if leaves > args.chunk:
                print(f"  exact Verified.join {axis} {hu} {hl}")
            else:
                print(f"  apply Verified.packed (fuel := {fuel}) (bits := {hex(bits)})")
                print("  decide +kernel")
            print()
            return name

        if batch and batch != "join":
            index = int(batch)
            if index < 0 or index >= len(batches):
                parser.error("batch out of range")
            for sub, subbox, path in batches[index]:
                emit(sub, subbox, path)
        else:
            emit(node, box, args.path)
        print("end HeunSpectralTrees.Finite.High.Generated")
    if args.batch == "all":
        for j in range(len(batches)):
            print(f"-- MODULE Row{args.row}Part{j:03d}")
            output(str(j))
        print(f"-- MODULE Row{args.row}")
        output("join")
    else:
        output(args.batch)


if __name__ == "__main__":
    main()
