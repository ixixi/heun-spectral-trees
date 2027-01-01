#!/usr/bin/env python3
"""Emit Lean checks for a suffix of the original batches in row 0, 1, 3 or 4.

Read the output of suggest_tight.cpp on standard input. The path names,
box endpoints, batch boundaries and join modules are the ones determined
by the original row plans. Only the subtrees below those boundaries change.
Lean checks every endpoint and every leaf, even if the plan generator errs.
"""
from argparse import ArgumentParser
from pathlib import Path
import sys

from pack_plan import child, groups, lean_box, pack, parse_tree, root_box


def original_blocks(row):
    text = (Path(__file__).with_name(f"row{row}.plan")).read_text()
    index, depth, data = text.split()
    tree = parse_tree(data)
    if int(index) != row or pack(tree)[2] != int(depth) + 1:
        raise ValueError("invalid original plan")
    batches = []
    size = 0
    for path, node, box in groups(tree, root_box(row, False), "", 400):
        leaves = pack(node)[3]
        if size + leaves > 400 or not batches:
            batches.append([])
            size = 0
        batches[-1].append((path, box, leaves))
        size += leaves
    return batches


def print_proof(row, tree, coords, path):
    name = f"row{row}_{path}"
    bits, _, fuel, leaves = pack(tree)
    if leaves > 64:
        axis, upper, lower = tree
        hu = print_proof(row, upper, child(coords, axis, "U"), path + "U")
        hl = print_proof(row, lower, child(coords, axis, "L"), path + "L")
    print("set_option maxHeartbeats 20000000 in")
    print(f"theorem {name} : Verified {row} {lean_box(coords)} := by")
    if leaves > 64:
        print(f"  exact Verified.join {axis} {hu} {hl}")
    else:
        print(f"  apply Speed.tightPacked (fuel := {fuel}) (bits := {hex(bits)})")
        print("  decide +kernel")
    print()
    return name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--row", type=int, choices=[0, 1, 3, 4], required=True)
    parser.add_argument("--start", type=int, required=True, help="first new batch")
    parser.add_argument("--batch", required=True, help="a batch number or 'all'")
    parser.add_argument("--limit", type=int, choices=[400], default=400)
    parser.add_argument("--chunk", type=int, choices=[64], default=64)
    args = parser.parse_args()
    row = args.row
    batches = original_blocks(row)
    if not 0 <= args.start <= len(batches):
        parser.error("start out of range")
    indices = range(args.start, len(batches))
    if args.batch != "all":
        n = int(args.batch)
        if n not in indices:
            parser.error("batch out of range")
        indices = [n]
    trees = {}
    for line in sys.stdin:
        r, path, data = line.split()
        if int(r) != row:
            continue
        if path in trees:
            parser.error("duplicate path")
        trees[path] = parse_tree(data)
    plans = batches[args.start:] if row == 4 else batches
    if trees.keys() != {p for batch in plans for p, _, _ in batch}:
        parser.error("paths differ from the original block boundaries")
    for i in indices:
        if args.batch == "all":
            print(f"-- MODULE Row{row}Part{i:03d}")
        print("module\n")
        print("public import HeunSpectralTrees.Spatial.Proofs.Tight")
        print("\n@[expose] public section\n\nnamespace HeunSpectralTrees.Finite.High.Generated\n")
        for path, box, limit in batches[i]:
            if pack(trees[path])[3] > limit:
                parser.error("replacement block grew")
            print_proof(row, trees[path], box, path)
        print("end HeunSpectralTrees.Finite.High.Generated")


if __name__ == "__main__":
    main()
