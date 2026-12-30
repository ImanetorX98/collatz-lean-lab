"""Crivello esatto delle classi residue per la discesa in Collatz."""

import argparse


def step(n):
    return (3 * n + 1) // 2 if n % 2 else n // 2


def sieve(max_depth):
    """Genera profondità e classi in cui la discesa resta da certificare."""
    # (residuo, moltiplicatore, immagine del residuo)
    # Dopo k passi, T^k(r + 2^k q) = image + multiplier * q.
    classes = [(0, 1, 0)]
    modulus = 1
    for depth in range(1, max_depth + 1):
        next_classes = []
        next_modulus = 2 * modulus
        for residue, multiplier, image in classes:
            for bit in (0, 1):
                child = residue + bit * modulus
                value = image + bit * multiplier
                next_image = step(value)
                next_multiplier = multiplier * (3 if value % 2 else 1)

                # Il minimo rappresentante ammissibile è maggiore di 1.
                q = int(child < 2)
                if (next_multiplier < next_modulus
                        and next_image + next_multiplier * q
                        < child + next_modulus * q):
                    continue
                next_classes.append((child, next_multiplier, next_image))
        classes = next_classes
        yield depth, classes
        modulus = next_modulus


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("depth", type=int, nargs="?", default=20)
    args = parser.parse_args()
    if args.depth < 1:
        parser.error("la profondità deve essere positiva")
    print("passi  classi aperte  quota")
    for depth, classes in sieve(args.depth):
        print(f"{depth:5}  {len(classes):13}  {len(classes) / (1 << depth):.6%}")


if __name__ == "__main__":
    main()
