# Esperimento sui candidati al minimo controesempio

Per le dimostrazioni e le ipotesi, vedi [Esclusioni per ricongiungimento di orbite](ricongiungimenti.md).

## Conteggi esatti

| \(k\) | Aperte dopo discesa, mod \(2^k\) | Aperte dopo ricongiungimento, mod \(2^k\) | Aperte dopo predecessore, mod \(3\cdot2^k\) | Quota finale |
|---:|---:|---:|---:|---:|
| 4 | 3 | 3 | 6 | 12,5000% |
| 8 | 19 | 16 | 32 | 4,1667% |
| 12 | 226 | 182 | 364 | 2,9622% |
| 16 | 2.114 | 1.720 | 3.440 | 1,7497% |
| 20 | 27.328 | 22.244 | 44.488 | 1,4142% |

«Aperta» significa che i criteri applicati non escludono un minimo controesempio nella classe. A \(k=20\), il ricongiungimento elimina altre 5.084 classi modulo \(2^{20}\), pari al 18,60% di quelle rimaste dopo la discesa. I valori della terza e quarta colonna hanno moduli diversi: la quota finale ha sempre denominatore \(3\cdot2^k\).

## Riproduzione

Dalla radice del progetto, con Python 3 e senza dipendenze esterne:

```sh
python3 -B lab/ricongiungimenti.py 4 8 12 16 20
```

[Lo script](../lab/ricongiungimenti.py) riusa il crivello di [collatz.py](../collatz.py) per la discesa. Per ogni profondità richiesta visita poi tutti i residui in ordine crescente, conserva il primo residuo per ogni coppia \((3^{s_k},T^k)\) ed esclude i candidati che hanno un residuo precedente con la stessa coppia. Questo passaggio enumera \(2^k\) residui e usa fino a \(k\) iterazioni per ciascuno.

Controllo indipendente effettuato a profondità da 1 a 12 e per \(q=1,2,17\). Per ogni blocco ho iterato \(T\) su tutti i numeri \(2^kq+r\) in ordine di \(r\), registrando i valori finali già visti. Su 1.521 candidati rimasti dopo la discesa, il responso della tabella affine coincide sempre con l'esistenza di un ricongiungimento allo stesso passo con un numero minore nello stesso blocco. Il confronto verifica l'esperimento sui blocchi scelti; la validità universale dei certificati deriva dal lemma affine.

## Pista da approfondire

Cercare certificati \(T^i(n)=T^j(m)\) con \(m<n\) e \(j>i\), consentendo a \(m\) di appartenere a un blocco diverso. Fissati i vettori di parità dei due cammini, l'uguaglianza diventa un'equazione lineare nei quozienti delle classi residue. Per trasformare un riscontro in certificato occorre ricavare le congruenze che rendono intero \(m\) e dimostrare \(1\le m<n\) per ogni valore ammesso del quoziente. Una prima verifica mirata è applicare questo criterio alla famiglia \(n\equiv-1\pmod{2^k}\), iniziando dai multipli di 3 che sfuggono ai tre filtri.

## Ricongiungimenti misti

Certificati del [teorema dei ricongiungimenti misti](ricongiungimenti.md#ricongiungimenti-misti), cercati in modo esaustivo con [ricongiungimenti_misti.py](../lab/ricongiungimenti_misti.py): fino a \(K\) passi in avanti, poi all'indietro finché il coefficiente può ancora scendere sotto \(N=2^K3^B\).

**Validazione.**
- Con `--modo stesso-passo` lo script riproduce la colonna «ricongiungimento» della tabella sopra: 16, 182, 1720 classi aperte per \(K=8,12,16\).
- A \(K\le2\) la parte 3-adica riproduce il crivello di Bařina (Tabella 1): 33,33% eliminato a \(3^1\), 44,44% a \(3^2\) e \(3^3\), 45,68% a \(3^4\).
- Circa 73.000 controlli numerici sui certificati, iterando \(T\) su valori concreti di \(q\), compresi \(q\) casuali fino a \(10^{40}\): nessun errore.

**Classi aperte** (quota su \(N=2^K3^B\)):

| \(K\) | solo discesa | + stesso passo (\(B=0\)) | + misti (\(B=0\)) | misti, \(B=2\) | misti, \(B=4\) |
|---:|---:|---:|---:|---:|---:|
| 8 | 7,42% | 6,25% | 6,25% | 3,47% | 3,33% |
| 12 | 5,52% | 4,44% | 3,52% | 1,95% | — |
| 16 | 3,23% | 2,62% | 2,08% | 1,16% | 1,104% |
| 20 | 2,61% | 2,12% | 1,51% | 0,84% | 0,803% |

A \(K=16\), \(B=6\): 1,084% di classi aperte; la parte 3-adica elimina il 47,88% (contro il 45,95% della Tabella 1 di Bařina).

**Osservazioni.**
1. *I ricongiungimenti con \(j<i\) rendono più di quelli allo stesso passo.* A \(K=20\), \(B=0\) le classi aperte scendono da 22.244 a 15.870 (−28,7%). Questi certificati sono già noti: «Path-Merging Sieve» e «Odd-Even-Even Sieve» di Angeltveit 2026, Lemma 9 di Hercher 2023. Le regole di Angeltveit da sole lasciano 16.264 classi, quindi la ricerca esaustiva aggiunge solo il 2,4%. Vedi [letteratura-ricongiungimenti.md](letteratura-ricongiungimenti.md).
2. *Fino a \(B=3\) la parte 3-adica è indipendente da quella 2-adica.* Le classi aperte sono esattamente \(1,\ 2/3,\ 5/9,\ 5/9\) volte quelle a \(B=0\), per ogni \(K\) provato. Da \(B=4\) non più: la quota eliminata cresce con \(K\) (a \(B=4\): 45,68% per \(K\le2\), 46,09% per \(K=4\), 46,76% per \(K=8\), 46,86% per \(K=10\)). Combinare informazione 2-adica e 3-adica nello stesso certificato rende quindi più dei due crivelli di Bařina applicati separatamente.
3. *Certificati con \(j>i\ge1\) non hanno escluso nessuna classe che non fosse già esclusa da altri tipi*, nei casi provati.
4. A \(B=6\), già con \(K=1\), lo script esclude il 46,23% contro il 45,95% della Tabella 1 di Bařina. Probabilmente il suo crivello usa una profondità all'indietro limitata; da verificare sul suo codice.

**Cosa questo non dà.** Il guadagno è una costante, non un cambio di natura. A ogni \((K,B)\) finito resta una quota positiva di classi aperte; per \(B=0\) la famiglia \(n\equiv-1\pmod{2^K}\) resta sempre aperta, come dimostrato. Raffinare il crivello velocizza le verifiche e chiarisce la struttura, ma non avvicina una dimostrazione.

**Formalizzazione.** In [Merge.lean](../lean/CollatzLean/Merge.lean) sono dimostrati in Lean 4 + Mathlib, senza `sorry`: il criterio del minimo controesempio (`not_minimal_of_merge`), i quattro passi su forme affini, il teorema generale `class_certified` e l'esempio \(T^6(256q+207)=T(216q+175)\) per ogni \(q\).
