"""Confronto tra le regole di Angeltveit (arXiv:2602.10466, §2) e la ricerca
esaustiva di ricongiungimenti misti, su classi modulo 2^K (B = 0).

Regole di Angeltveit, applicate a una classe n = 2^K q + r per ogni q:
* Descent Sieve: T^k(n) < n;
* Path-Merging Sieve: y = T^k(n) con almeno un passo dispari, y ≡ 2 (mod 3)
  e (2y - 1)/3 < n;
* Odd-Even-Even Sieve (Hercher 2023, Lemma 9): y = T^k(n) seguito da l > 0
  passi dispari e poi 2 pari, e (y - 1)/2 < n.

Uso: python confronto_angeltveit.py K [K ...]
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
from collatz import sieve  # noqa: E402
from ricongiungimenti_misti import certificate  # noqa: E402


def angeltveit(r: int, K: int) -> bool:
    N = 1 << K
    q0 = 1 if r < 2 else 0

    def smaller(c, d):
        return c <= N and c * q0 + d < N * q0 + r

    # orbita affine y_i = a_i q + b_i, i = 0..K, e parità dei passi
    a, b, s = N, r, 0
    forms, par = [(a, b, s)], []
    for _ in range(K):
        par.append(b & 1)
        if b & 1:
            a, b, s = 3 * a // 2, (3 * b + 1) // 2, s + 1
        else:
            a, b = a // 2, b // 2
        forms.append((a, b, s))
    for i, (a, b, s) in enumerate(forms):
        if i > 0 and smaller(a, b):
            return True
        if s >= 1 and b % 3 == 2 and smaller(2 * a // 3, (2 * b - 1) // 3):
            return True
        # odd-even-even: par[i..i+l-1] = 1, par[i+l] = par[i+l+1] = 0
        if i < K and par[i] == 1:
            l = 0
            while i + l < K and par[i + l] == 1:
                l += 1
            if i + l + 1 < K and par[i + l] == 0 and par[i + l + 1] == 0:
                if smaller(a // 2, (b - 1) // 2):
                    return True
    return False


def main():
    Ks = [int(x) for x in sys.argv[1:]] or [8, 12, 16, 20]
    print(" K   discesa   aperte Angeltveit   aperte esaustiva   solo esaustiva   solo Angeltveit")
    for depth, classes in sieve(max(Ks)):
        if depth not in Ks:
            continue
        surv = [res for res, _, _ in classes]
        open_a = {r for r in surv if not angeltveit(r, depth)}
        open_e = {r for r in surv if certificate(r, depth, 0, "tutti") is None}
        print(f"{depth:2}  {len(surv):8}  {len(open_a):18}  {len(open_e):17}  "
              f"{len(open_a - open_e):15}  {len(open_e - open_a):16}")


if __name__ == "__main__":
    main()
