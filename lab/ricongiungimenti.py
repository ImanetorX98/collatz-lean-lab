"""Conta i candidati al minimo controesempio modulo 3 * 2^k."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from collatz import sieve, step


def first_in_block(depth):
    """Minimo residuo per ogni coppia (coefficiente, immagine)."""
    modulus = 1 << depth
    first = {}
    for residue in range(modulus):
        value, multiplier = residue, 1
        for _ in range(depth):
            if value % 2:
                multiplier *= 3
            value = step(value)
        first.setdefault((multiplier, value), residue)
    return first


def count_candidates(depth, open_classes):
    first = first_in_block(depth)
    remaining = sum(
        first[multiplier, image] == residue
        for residue, multiplier, image in open_classes
    )
    # Ogni classe modulo 2^k ha tre estensioni modulo 3 * 2^k.
    return remaining, 2 * remaining


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("depth", nargs="*", type=int, default=[4, 8, 12, 16, 20])
    args = parser.parse_args()
    if min(args.depth) < 1:
        parser.error("le profondità devono essere positive")
    depths = set(args.depth)
    print("k  aperte (discesa)  aperte (+ ricong.)  aperte mod 3*2^k (+ predecessore)")
    for depth, classes in sieve(max(depths)):
        if depth in depths:
            remaining, combined = count_candidates(depth, classes)
            print(f"{depth:2}  {len(classes):16}  {remaining:18}  {combined:12}")


if __name__ == "__main__":
    main()
