"""Soglia sul tempo di arresto del coefficiente per la congettura CST di Terras.

Un controesempio n alla CST con j = tau(n) e q passi dispari soddisfa
    2^j * n^q <= (3n + 1)^q     (vedi note/cst-terras.md e lean/CollatzLean/CST.lean),
cioè j/q <= log2(3 + 1/n). Inoltre j/q > log2(3) = delta.
Se n > N, la frazione j/q sta in I = (delta, delta + eps], con eps = log2(1 + 1/(3N)).

Certificato: frazioni vicine di Farey a/b < delta e c/d > delta + eps (bc - ad = 1).
Ogni frazione in (a/b, c/d) ha numeratore >= a + c, quindi j >= a + c.
Le disuguaglianze sono verificate con aritmetica a intervalli (mpmath.iv).

Uso: python cst_soglia.py
"""
from mpmath import iv, mp

iv.dps = 120
DELTA = iv.log(3) / iv.log(2)


def lt(x, y):
    """x < y certificato per intervalli; errore se non decidibile."""
    if x.b < y.a:
        return True
    if x.a > y.b:
        return False
    raise ValueError("precisione insufficiente")


def soglia(N):
    eps = iv.log(1 + iv.mpf(1) / (3 * iv.mpf(N))) / iv.log(2)
    top = DELTA + eps
    a, b, c, d = 1, 1, 2, 1  # 1/1 < delta < 2/1
    # il bordo destro iniziale deve stare strettamente sopra l'intervallo (falso per N molto piccolo)
    if not lt(top, iv.mpf(c) / d):
        raise ValueError("N troppo piccolo: delta + eps >= 2")
    while True:
        p, q = a + c, b + d
        m = iv.mpf(p) / q
        if lt(m, DELTA):
            # quanti passi a sinistra di seguito: massimo k con (a + k c)/(b + k d) < delta
            k_lo, k_hi = 1, 1
            while lt(iv.mpf(a + 2 * k_hi * c) / (b + 2 * k_hi * d), DELTA):
                k_hi *= 2
            k_hi *= 2
            while k_hi - k_lo > 1:
                k = (k_lo + k_hi) // 2
                if lt(iv.mpf(a + k * c) / (b + k * d), DELTA):
                    k_lo = k
                else:
                    k_hi = k
            a, b = a + k_lo * c, b + k_lo * d
        elif lt(top, m):
            # passi a destra: massimo k con (k a + c)/(k b + d) > top
            k_lo, k_hi = 1, 1
            while lt(top, iv.mpf(2 * k_hi * a + c) / (2 * k_hi * b + d)):
                k_hi *= 2
            k_hi *= 2
            while k_hi - k_lo > 1:
                k = (k_lo + k_hi) // 2
                if lt(top, iv.mpf(k * a + c) / (k * b + d)):
                    k_lo = k
                else:
                    k_hi = k
            c, d = k_lo * a + c, k_lo * b + d
        else:
            # m in (delta, top]: deve essere certificato che m > delta e m <= top
            assert lt(DELTA, m) and not lt(top, m)
            assert b * c - a * d == 1
            return (a, b), (c, d), (p, q)


def main():
    casi = [
        ("controllo Rozier-Terracol, m1 = 23 035 537 407 (atteso 301 994)", 23035537407),
        ("CST verificata per n <= 2.8e19 (Rozier-Terracol, Cor. 5.4)", 28 * 10**18),
        ("ipotetico: CST verificata per n <= 2^71", 2**71),
    ]
    for nome, N in casi:
        (a, b), (c, d), (p, q) = soglia(N)
        print(f"{nome}:\n  a/b = {a}/{b} < delta,  c/d = {c}/{d} > delta + eps,  "
              f"bc - ad = {b * c - a * d}\n  => ogni controesempio con n > N ha tau(n) >= {p} (q = {q})")


if __name__ == "__main__":
    main()
