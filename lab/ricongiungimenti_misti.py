"""Certificati di ricongiungimento misti T^i(n) = T^j(m), m < n, per classi mod 2^K 3^B.

Una classe n = N q + r (N = 2^K 3^B, 0 <= r < N) è *certificata* se esistono
i, j >= 0 e una forma affine m = c q + d con
    T^i(N q + r) = T^j(c q + d)   per ogni q >= 0   e   m < n per ogni q >= q0,
dove q0 = 1 se r < 2 (n = 1 non conta), altrimenti 0. Allora nessun n della
classe è il minimo controesempio (vedi note/ricongiungimenti.md).

Le forme affini restano valide per ogni q finché le scelte di ramo non dipendono
da q:
* passo in avanti da y = a q + b: serve a pari; la parità è quella di b;
* passo all'indietro pari, y -> 2y: sempre lecito;
* passo all'indietro dispari, y -> (2y - 1)/3: serve 3 | a, b ≡ 2 (mod 3) e
  (2b - 1)/3 dispari (il nuovo coefficiente 2a/3 è pari, quindi la parità di m
  non dipende da q).

Casi particolari: i = 0 è il crivello dei predecessori (Bařina, "3^k sieve");
j = 0 è la discesa (Terras, "2^k sieve"); j = i con B = 0 è il ricongiungimento
allo stesso passo di note/ricongiungimenti.md.

Uso: python ricongiungimenti_misti.py K B [--modo tutti|stesso-passo]
"""
import argparse
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from collatz import sieve  # noqa: E402

LOG2_3 = math.log2(3)


def v(n: int, p: int) -> int:
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def certificate(r: int, K: int, B: int, mode: str):
    """Restituisce (i, j, c, d) se la classe r mod 2^K 3^B è certificata."""
    N = (1 << K) * 3**B
    q0 = 1 if r < 2 else 0

    def smaller(c: int, d: int) -> bool:
        return c <= N and c * q0 + d < N * q0 + r

    a, b = N, r
    for i in range(K + 1):
        if i > 0:
            if b & 1:
                a, b = 3 * a // 2, (3 * b + 1) // 2
            else:
                a, b = a // 2, b // 2
            if smaller(a, b):
                return (i, 0, a, b)  # discesa
        if mode == "stesso-passo" and i < K:
            continue
        # ricerca all'indietro da y_i = a q + b
        # c = 3^alpha 2^beta * (fattore coprimo, qui assente); il passo pari
        # aumenta beta+alpha, il dispari lo lascia invariato: potatura su
        # 2^(alpha+beta) > N, cioè c resta > N anche usando tutti i fattori 3.
        stack = [(a, b, 0)]
        while stack:
            c, d, j = stack.pop()
            if j > 0 and smaller(c, d) and (mode != "stesso-passo" or j == i):
                return (i, j, c, d)
            if mode == "stesso-passo" and j == i:
                continue
            al, be = v(c, 3), v(c, 2)
            if al + be > math.log2(N) + 1e-9:
                continue
            # dispari
            if c % 3 == 0 and d % 3 == 2:
                d2 = (2 * d - 1) // 3
                if d2 & 1:
                    # evita di ripercorrere all'indietro il cammino di n stesso
                    stack.append((2 * c // 3, d2, j + 1))
            # pari
            stack.append((2 * c, 2 * d, j + 1))
    return None


def run(K: int, B: int, mode: str, verbose: bool = False):
    survivors = None
    for depth, classes in sieve(K):
        if depth == K:
            survivors = [res for res, _, _ in classes]
    M = 1 << K
    open_cls, stats = [], {}
    for r2 in survivors:
        for t in range(3**B):
            r = r2 + M * t
            cert = certificate(r, K, B, mode)
            if cert is None:
                open_cls.append(r)
            else:
                key = "discesa" if cert[1] == 0 else (
                    "predecessore (i=0)" if cert[0] == 0 else
                    "stesso passo (j=i)" if cert[0] == cert[1] else
                    "misto j<i" if cert[1] < cert[0] else "misto j>i")
                stats[key] = stats.get(key, 0) + 1
    return survivors, open_cls, stats


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("K", type=int)
    ap.add_argument("B", type=int)
    ap.add_argument("--modo", default="tutti", choices=["tutti", "stesso-passo"])
    args = ap.parse_args()
    surv, open_cls, stats = run(args.K, args.B, args.modo)
    N = (1 << args.K) * 3**args.B
    print(f"K={args.K} B={args.B} modo={args.modo}: sopravvissuti discesa mod 2^K = {len(surv)}, "
          f"classi mod 2^K*3^B da esaminare = {len(surv) * 3**args.B}")
    print(f"  aperte = {len(open_cls)} su N = {N}  (quota {len(open_cls) / N:.4%})")
    for k_, v_ in sorted(stats.items()):
        print(f"  certificate da {k_}: {v_}")


if __name__ == "__main__":
    main()
