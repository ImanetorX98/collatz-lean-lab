# collatz-lean-lab

Experiments, formal proofs and notes on the Collatz (3x+1) problem: residue-class sieves, orbit merges, Terras' coefficient stopping time conjecture, and Lean 4 formalizations of recent results.

This repository does **not** claim a proof of the Collatz conjecture. It collects reproducible computations, machine-checked lemmas and one small new observation, described below.

Throughout, `T(n) = n/2` for even `n` and `T(n) = (3n+1)/2` for odd `n`.

## Main result: a threshold for Terras' CST conjecture

Terras' coefficient stopping time (CST) conjecture says that every `n ≥ 2` first falls below itself exactly at its coefficient stopping time `τ(n)`, the first `j` with `3^q / 2^j < 1` (`q` = number of odd steps). Rozier and Terracol ([arXiv:2502.00948](https://arxiv.org/abs/2502.00948), Discrete Math. 2026) verified it for all `n ≤ 2.8·10^19`.

> **Theorem.** The CST conjecture holds for every `n ≥ 2` with `τ(n) < 10 439 860 591`.

The proof combines three ingredients:

1. Rozier–Terracol's verification up to `2.8·10^19`.
2. An elementary inequality: if `T^i(n) ≥ n` for all `i ≤ j`, then `2^j n^q ≤ (3n+1)^q`. It is formalized in Lean (`key_inequality`).
3. A Farey-neighbour certificate for `log₂ 3`, found with interval arithmetic (`lab/cst_soglia.py`) and verified in Lean.

The whole deduction is formalized in Lean (`CSTThreshold.lean`): `cst_threshold` proves that a counterexample with `n ≥ 2.8·10^19` has `τ(n) ≥ 10 439 860 591`, and `cst_of_small_tau` proves the theorem above, taking Rozier–Terracol's verification as an explicit hypothesis. Only that external computation is not formalized. The conditional extension to `114 208 327 604` below is not formalized either.

A conditional extension gives `τ(n) ≥ 114 208 327 604` if every `n < 2^71` has stopping time below `10^10`.

- Note (English, 4 pages): [`nota/cst-threshold.pdf`](nota/cst-threshold.pdf)
- Working notes and audit (Italian): [`note/cst-terras.md`](note/cst-terras.md)

## Lean 4 formalization (`lean/`)

All files build with Lean 4 + Mathlib, contain no `sorry`, and depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

| File | Content |
|---|---|
| `Basic.lean` | Accelerated map `T`, parity vectors. **Terras' theorem**: equal parity vectors of length `k` ⇔ congruent mod `2^k`; bijection on `Fin (2^k)`. |
| `Merge.lean` | Minimal-counterexample criterion via orbit merges `T^[i] n = T^[j] m`; steps on affine forms `a·q + b`; `class_certified` (a certificate excludes a whole residue class). |
| `Sieves.lean` | Hercher 2023, Lemmas 8 and 9; Angeltveit 2026, Lemmas 2.6–2.8; soundness of the mod-9 preimage, path-merging and odd-even-even sieves. |
| `CST.lean` | `iterate_lower`, `key_inequality`, `cst_counterexample_bound`. |
| `CSTThreshold.lean` | Farey lemma; `2^9809721694 < 3^6189245291` and the upper certificate, via 22-digit bounds on `log 2` and `log(3/2)` from Mathlib's series; `cst_threshold`, `cst_of_small_tau`. |

```sh
cd lean
lake exe cache get   # download the Mathlib cache
lake build
```

## Computational lab (`lab/`)

```sh
python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
clang -O3 -march=native -o lab/verify lab/verify.c -lpthread
```

| Script | Purpose |
|---|---|
| `verify.c` | Multithreaded convergence verifier with a mod `2^k` sieve and 128-bit arithmetic. Validated against OEIS A076227 and A060412. |
| `analysis.py` | Terras' bijection, stopping-time tail vs `S_k/2^k`, total stopping time vs the stochastic model. |
| `ricongiungimenti.py`, `../collatz.py` | Descent sieve and same-step merges. |
| `ricongiungimenti_misti.py` | Exhaustive search of mixed merge certificates `T^i(n) = T^j(m)`, `m < n`, on classes mod `2^K 3^B`. |
| `confronto_angeltveit.py` | Comparison with Angeltveit's sieve rules. |
| `cst_soglia.py` | Farey certificate for the CST threshold. |

## What is new and what is not

The literature search is in [`note/letteratura-ricongiungimenti.md`](note/letteratura-ricongiungimenti.md) (Italian) and [`BIBLIOGRAFIA.md`](BIBLIOGRAFIA.md).

- **Known.**
  - Descent, same-step merges and predecessor sieves: Terras, Bařina 2025.
  - Mixed merges: Hercher 2018 and 2023, Angeltveit 2026.
  - Their use in lower bounds on cycle length: Hercher 2018.
  - Our counts match published or publicly available ones.
- **Apparently not published** (as far as we could find): the explicit CST threshold above; an exhaustive search of merge certificates (about 2.4% fewer open classes than Angeltveit's rules at depth 20); and combined 2-adic × 3-adic certificates (slightly more than Bařina's mod `3^k` sieve). The last two are small, technical gains.
- The CST result was independently audited with Codex: "correct with reservations", and the reservations were addressed (see the audit section of `note/cst-terras.md`).

## Sources

`Fonti/README.md` lists the sources with references and links. The PDFs themselves are not redistributed.

## AI assistance

Computations, Lean proofs and literature searches were carried out with the assistance of AI models (Claude by Anthropic; independent audit with Codex by OpenAI). Responsibility for the content rests with the author.

## License

Code: MIT (see `LICENSE`). Notes and the PDF note: © 2026 Iman Rosignoli.
