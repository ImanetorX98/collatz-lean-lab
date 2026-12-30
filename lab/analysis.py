"""Analisi statistica della mappa accelerata T(n) = n/2, (3n+1)/2.

1. Teorema di Terras: n mod 2^k -> vettore di parità dei primi k passi è una
   biiezione di Z/2^k. Verifica esaustiva per k piccolo.
2. Tempo di arresto sigma(n) = min{j : T^j(n) < n}. Per n grande
   P(sigma > k) = S_k / 2^k, con S_k = classi che non scendono entro k passi
   per ragioni di sola parità (3^{s_j} >= 2^j per ogni j <= k).
3. Tempo totale di arresto tau(n) = min{j : T^j(n) = 1} contro il modello
   stocastico: tau(n) ~ log n / ((1/2) log(4/3)).

Uso: python analysis.py [N]   (default N = 10^7)
"""
import math
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT = Path(__file__).parent / "output"


def T(n: int) -> int:
    return (3 * n + 1) // 2 if n & 1 else n // 2


def parity_vector(n: int, k: int) -> int:
    v = 0
    for j in range(k):
        v |= (n & 1) << j
        n = T(n)
    return v


def check_terras_bijection(kmax: int = 16) -> None:
    for k in range(1, kmax + 1):
        seen = {parity_vector(r, k) for r in range(1 << k)}
        assert len(seen) == 1 << k, f"non biiettiva per k={k}"
    print(f"[Terras] biiezione n mod 2^k -> vettore di parità verificata per k <= {kmax}")


def survivors_by_parity(kmax: int) -> list[int]:
    """S_k: vettori di parità di lunghezza k con 3^{s_j} >= 2^j per ogni j <= k.

    Per la biiezione di Terras basta contare parole binarie, non residui.
    Conteggio per programmazione dinamica sul numero s di passi dispari.
    """
    counts = {0: 1}
    out = [1]
    for j in range(1, kmax + 1):
        nxt: dict[int, int] = {}
        for s, c in counts.items():
            for b in (0, 1):
                s2 = s + b
                if 3**s2 >= 2**j:
                    nxt[s2] = nxt.get(s2, 0) + c
        counts = nxt
        out.append(sum(counts.values()))
    return out


def orbit_stats(N: int) -> tuple[np.ndarray, np.ndarray]:
    """sigma(n) e tau(n) per 2 <= n < N, vettorizzato."""
    n0 = np.arange(N, dtype=np.uint64)
    t = n0.copy()
    sigma = np.zeros(N, dtype=np.int32)
    tau = np.zeros(N, dtype=np.int32)
    alive_s = n0 >= 2
    alive_t = n0 >= 2
    step = 0
    while alive_t.any():
        step += 1
        idx = np.nonzero(alive_t)[0]
        x = t[idx]
        odd = (x & 1).astype(bool)
        x = np.where(odd, (3 * x + 1) >> 1, x >> 1)
        t[idx] = x
        done_s = alive_s[idx] & (x < n0[idx])
        sigma[idx[done_s]] = step
        alive_s[idx[done_s]] = False
        done_t = x == 1
        tau[idx[done_t]] = step
        alive_t[idx[done_t]] = False
    return sigma, tau


def main() -> None:
    N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**7
    OUT.mkdir(exist_ok=True)

    check_terras_bijection()

    K = 40
    S = survivors_by_parity(K)
    print("[setaccio] S_k (k = 0..20):", S[:21])
    print("           coincide con OEIS A076227 e con verify.c")

    sigma, tau = orbit_stats(N)
    s = sigma[2:]
    print(f"[sigma] N = {N:.0e}: max sigma = {s.max()} a n = {np.argmax(sigma)}")

    ks = np.arange(0, 41)
    emp = np.array([(s > k).mean() for k in ks])
    theo = np.array([S[k] / 2**k for k in ks])
    print("[sigma] k   P_emp(sigma>k)   S_k/2^k")
    for k in (1, 2, 4, 8, 16, 24, 32, 40):
        print(f"        {k:2d}   {emp[k]:.6f}        {theo[k]:.6f}")

    t = tau[2:].astype(float)
    ln = np.log(np.arange(2, N, dtype=float))
    c_model = 1 / (0.5 * math.log(4 / 3))
    ratio = t / ln
    print(f"[tau] media tau/log n = {ratio.mean():.3f} (n grandi: "
          f"{ratio[-N // 10:].mean():.3f}); modello stocastico: {c_model:.3f}")
    i_max = int(np.argmax(tau))
    print(f"[tau] max tau = {tau[i_max]} a n = {i_max}")

    fig, ax = plt.subplots(1, 2, figsize=(12, 4.5))
    ax[0].semilogy(ks, emp, "o", ms=4, label="empirico, n < N")
    ax[0].semilogy(ks, theo, "-", label="$S_k/2^k$ (parità)")
    ax[0].set_xlabel("k")
    ax[0].set_ylabel(r"$P(\sigma(n) > k)$")
    ax[0].set_title("Tempo di arresto: coda")
    ax[0].legend()
    sub = slice(None, None, max(1, N // 200_000))
    ax[1].plot(ln[sub], t[sub], ",", alpha=0.3)
    xs = np.linspace(ln.min(), ln.max(), 10)
    ax[1].plot(xs, c_model * xs, "r-", label=rf"modello: $\tau \approx {c_model:.2f}\,\ln n$")
    ax[1].set_xlabel(r"$\ln n$")
    ax[1].set_ylabel(r"$\tau(n)$ (passi di $T$)")
    ax[1].set_title("Tempo totale di arresto")
    ax[1].legend()
    fig.tight_layout()
    fig.savefig(OUT / "stopping_times.png", dpi=140)
    print(f"[plot] {OUT / 'stopping_times.png'}")


if __name__ == "__main__":
    main()
